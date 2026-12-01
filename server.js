const express = require("express");
const fs = require("node:fs/promises");
const path = require("node:path");
const {
  createHash,
  pbkdf2,
  randomBytes,
  randomInt,
  randomUUID,
  timingSafeEqual,
} = require("node:crypto");
const mysql = require("mysql2/promise");
require("dotenv").config();

const app = express();
const PORT = Number(process.env.PORT) || 3000;
const DATA_FILE = path.join(__dirname, "data", "database.json");
const EBOOK_DIR = path.join(__dirname, "data", "ebooks");
const BACKGROUND_DIR = path.join(__dirname, "data", "backgrounds");
const MYSQL_HOST = process.env.MYSQL_HOST || "127.0.0.1";
const MYSQL_PORT = Number(process.env.MYSQL_PORT) || 3306;
const MYSQL_USER = process.env.MYSQL_USER || "root";
const MYSQL_PASSWORD = process.env.MYSQL_PASSWORD || "";
const MYSQL_DATABASE = process.env.MYSQL_DATABASE || "lanrian";
const MYSQL_CREATE_DATABASE =
  process.env.MYSQL_CREATE_DATABASE === "true" ||
  (!process.env.VERCEL && process.env.MYSQL_CREATE_DATABASE !== "false");
const DEMO_PASSWORD_RESET = process.env.DEMO_PASSWORD_RESET !== "false";
const COLLECTIONS = [
  "cats",
  "courses",
  "lessons",
  "qs",
  "res",
  "certs",
  "users",
  "news",
  "videos",
];
const SESSION_COOKIE = "botany_session";
const VISITOR_COOKIE = "botany_visitor";
const SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000;
const RESET_TTL_MS = 15 * 60 * 1000;
const PASSWORD_HASH_ITERATIONS = 600000;
const PASSWORD_HASH_BYTES = 32;
const PASSWORD_SALT_BYTES = 16;
const MAX_VISITOR_STREAMS = 2000;
const MAX_CHAT_MESSAGE_LENGTH = 2000;
const sessions = new Map();
const visitorStreams = new Map();
const chatMessageRates = new Map();
const passwordResetRequests = new Map();
let pool;
let totalVisitors = 0;

app.disable("x-powered-by");
app.use((req, res, next) => {
  res.set({
    "Content-Security-Policy":
      "default-src 'self'; base-uri 'self'; form-action 'self'; object-src 'none'; frame-ancestors 'none'; img-src 'self' data:; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src 'self' https://fonts.gstatic.com; frame-src https://www.youtube-nocookie.com",
    "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
    "Referrer-Policy": "strict-origin-when-cross-origin",
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
  });
  next();
});
app.use(express.json({ limit: "2mb" }));

function hashPassword(password) {
  const salt = randomBytes(PASSWORD_SALT_BYTES);
  return new Promise((resolve, reject) => {
    pbkdf2(
      password,
      salt,
      PASSWORD_HASH_ITERATIONS,
      PASSWORD_HASH_BYTES,
      "sha256",
      (error, derivedKey) => {
        if (error) return reject(error);
        resolve(
          `pbkdf2-sha256$${PASSWORD_HASH_ITERATIONS}$${salt.toString("hex")}$${derivedKey.toString("hex")}`,
        );
      },
    );
  });
}

function derivePasswordHash(password, salt, iterations) {
  return new Promise((resolve, reject) => {
    pbkdf2(
      password,
      salt,
      iterations,
      PASSWORD_HASH_BYTES,
      "sha256",
      (error, key) => {
        if (error) return reject(error);
        resolve(key);
      },
    );
  });
}

async function verifyPassword(password, encodedHash) {
  if (/^[a-f0-9]{64}$/i.test(encodedHash || "")) {
    const suppliedHash = createHash("sha256").update(password).digest();
    const storedHash = Buffer.from(encodedHash, "hex");
    return {
      valid:
        storedHash.length === suppliedHash.length &&
        timingSafeEqual(suppliedHash, storedHash),
      needsUpgrade: true,
    };
  }

  const match =
    typeof encodedHash === "string" &&
    encodedHash.match(
      /^pbkdf2-sha256\$(\d{6})\$([a-f0-9]{32})\$([a-f0-9]{64})$/i,
    );
  if (!match || Number(match[1]) !== PASSWORD_HASH_ITERATIONS) {
    return { valid: false, needsUpgrade: false };
  }

  const suppliedHash = await derivePasswordHash(
    password,
    Buffer.from(match[2], "hex"),
    PASSWORD_HASH_ITERATIONS,
  );
  const storedHash = Buffer.from(match[3], "hex");
  return {
    valid:
      storedHash.length === suppliedHash.length &&
      timingSafeEqual(suppliedHash, storedHash),
    needsUpgrade: false,
  };
}

function isValidPasswordHash(value) {
  return (
    typeof value === "string" &&
    (/^[a-f0-9]{64}$/i.test(value) ||
      /^pbkdf2-sha256\$600000\$[a-f0-9]{32}\$[a-f0-9]{64}$/i.test(value))
  );
}

function ensureVideoCollection(database) {
  if (
    database &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    !Object.prototype.hasOwnProperty.call(database, "videos")
  ) {
    database.videos = [];
  }
  if (
    database &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    !Object.prototype.hasOwnProperty.call(database, "backgroundImage")
  ) {
    database.backgroundImage = null;
  }
  return database;
}

function isBackgroundUrl(value) {
  return (
    typeof value === "string" &&
    /^\/api\/backgrounds\/[0-9a-f-]{36}\.(?:jpg|png|webp|gif)$/i.test(value)
  );
}

function getBackgroundExtension(buffer) {
  if (
    buffer.length >= 8 &&
    buffer.subarray(0, 8).equals(Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]))
  ) {
    return "png";
  }
  if (
    buffer.length >= 3 &&
    buffer[0] === 0xff &&
    buffer[1] === 0xd8 &&
    buffer[2] === 0xff
  ) {
    return "jpg";
  }
  if (
    buffer.length >= 6 &&
    ["GIF87a", "GIF89a"].includes(buffer.subarray(0, 6).toString("ascii"))
  ) {
    return "gif";
  }
  if (
    buffer.length >= 12 &&
    buffer.subarray(0, 4).toString("ascii") === "RIFF" &&
    buffer.subarray(8, 12).toString("ascii") === "WEBP"
  ) {
    return "webp";
  }
  return "";
}

async function readDatabase() {
  const [rows] = await pool.query(
    "SELECT payload FROM app_state WHERE id = 1",
  );
  if (!rows.length) return null;
  const database = ensureVideoCollection(
    typeof rows[0].payload === "string"
      ? JSON.parse(rows[0].payload)
      : rows[0].payload,
  );
  const [users] = await pool.query(
    "SELECT id, name, email, role FROM users ORDER BY id",
  );
  database.me = 0;
  database.users = users.map((user) => ({
    id: user.id,
    name: user.name,
    email: user.email,
    role: user.role,
  }));
  return database;
}

function isValidDatabase(database) {
  return (
    database !== null &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    Number.isInteger(database.me) &&
    Number.isInteger(database.pass) &&
    Number.isInteger(database.nid) &&
    COLLECTIONS.every((collection) => Array.isArray(database[collection])) &&
    database.cats.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.n === "string" &&
        typeof item.em === "string",
    ) &&
    database.courses.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cat) &&
        typeof item.t === "string" &&
        typeof item.ins === "string" &&
        typeof item.em === "string" &&
        typeof item.d === "string",
    ) &&
    database.lessons.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cid) &&
        typeof item.t === "string" &&
        typeof item.c === "string",
    ) &&
    database.qs.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cid) &&
        typeof item.q === "string" &&
        Array.isArray(item.o) &&
        item.o.every((option) => typeof option === "string") &&
        Number.isInteger(item.a) &&
        typeof item.x === "string",
    ) &&
    database.res.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.u) &&
        Number.isSafeInteger(item.c) &&
        (item.t === "pre" || item.t === "post") &&
        Number.isSafeInteger(item.s) &&
        Number.isSafeInteger(item.n) &&
        typeof item.at === "string",
    ) &&
    database.certs.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.u) &&
        Number.isSafeInteger(item.c) &&
        typeof item.at === "string" &&
        typeof item.code === "string",
    ) &&
    database.users.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.name === "string" &&
        typeof item.email === "string" &&
        (item.role === "admin" || item.role === "student") &&
        (typeof item.h !== "undefined"
          ? /^[a-f0-9]{64}$/i.test(item.h)
          : true),
    ) &&
    database.news.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.t === "string" &&
        typeof item.d === "string" &&
        typeof item.c === "string",
    ) &&
    database.videos.every(
      (video) =>
        video &&
        typeof video === "object" &&
        !Array.isArray(video) &&
        Number.isSafeInteger(video.id) &&
        video.id > 0 &&
        typeof video.t === "string" &&
        video.t.trim().length > 0 &&
        video.t.length <= 255 &&
        typeof video.d === "string" &&
        video.d.length <= 5000 &&
        isYouTubeUrl(video.url),
    ) &&
    database.prog !== null &&
    typeof database.prog === "object" &&
    !Array.isArray(database.prog)
  );
}

function isYouTubeUrl(value) {
  if (typeof value !== "string") return false;
  try {
    const url = new URL(value);
    if (url.protocol !== "https:") return false;
    const host = url.hostname.toLowerCase();
    let id = "";
    if (host === "youtu.be") {
      id = url.pathname.split("/")[1] || "";
    } else if (
      host === "youtube.com" ||
      host === "www.youtube.com" ||
      host === "m.youtube.com"
    ) {
      id =
        url.pathname === "/watch"
          ? url.searchParams.get("v") || ""
          : url.pathname.match(/^\/(?:embed|shorts)\/([^/]+)\/?$/)?.[1] || "";
    }
    return /^[A-Za-z0-9_-]{11}$/.test(id);
  } catch {
    return false;
  }
}

async function writeDatabase(database) {
  const connection = await pool.getConnection();
  const { users, ...state } = database;
  try {
    await connection.beginTransaction();
    const [storedUsers] = await connection.query(
      "SELECT id, password_hash FROM users FOR UPDATE",
    );
    const passwordHashes = new Map(
      storedUsers.map((user) => [user.id, user.password_hash]),
    );
    const usersToWrite = users.map((user) => ({
      ...user,
      h: user.h || passwordHashes.get(user.id),
    }));
    if (usersToWrite.some((user) => !isValidPasswordHash(user.h))) {
      throw new Error("Cannot save a user without a valid password hash");
    }
    state.me = 0;
    await connection.execute(
      `INSERT INTO app_state (id, payload) VALUES (1, ?)
       ON DUPLICATE KEY UPDATE payload = VALUES(payload)`,
      [JSON.stringify(state)],
    );
    await connection.query("DELETE FROM users");
    for (const user of usersToWrite) {
      await connection.execute(
        `INSERT INTO users (id, name, email, password_hash, role)
         VALUES (?, ?, ?, ?, ?)`,
        [user.id, user.name, user.email, user.h, user.role],
      );
    }
    await connection.commit();
  } catch (error) {
    await connection.rollback();
    throw error;
  } finally {
    connection.release();
  }
}

function getSessionToken(req) {
  return getCookie(req, SESSION_COOKIE);
}

function getCookie(req, name) {
  const cookies = (req.headers.cookie || "").split(";");
  const entry = cookies.find((cookie) =>
    cookie.trim().startsWith(`${name}=`),
  );
  return entry ? entry.trim().slice(name.length + 1) : "";
}

function getVisitorId(req, res) {
  const visitorId = getVisitorId(req, res);
  return visitorId.toLowerCase();
}

function isValidVisitorId(value) {
  return /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(
    value,
  );
}

function allowChatMessage(visitorId) {
  const now = Date.now();
  const windowMs = 60 * 1000;
  const rate = chatMessageRates.get(visitorId);
  if (!rate || now - rate.startedAt >= windowMs) {
    chatMessageRates.set(visitorId, { startedAt: now, count: 1 });
    if (chatMessageRates.size > 5000) {
      for (const [id, entry] of chatMessageRates) {
        if (now - entry.startedAt >= windowMs) chatMessageRates.delete(id);
      }
    }
    return true;
  }
  if (rate.count >= 15) return false;
  rate.count += 1;
  return true;
}

function visitorStatsMessage() {
  return `data: ${JSON.stringify({
    online: visitorStreams.size,
    total: totalVisitors,
  })}\n\n`;
}

function broadcastVisitorStats() {
  const message = visitorStatsMessage();
  for (const connections of visitorStreams.values()) {
    for (const response of connections) response.write(message);
  }
}

function setSessionCookie(res, token) {
  res.setHeader(
    "Set-Cookie",
    `${SESSION_COOKIE}=${token}; HttpOnly; Path=/; SameSite=Strict; Max-Age=${SESSION_TTL_MS / 1000}`,
  );
}

async function getAuthenticatedUser(req) {
  const token = getSessionToken(req);
  const session = sessions.get(token);
  if (!session || session.expiresAt <= Date.now()) {
    if (token) sessions.delete(token);
    return null;
  }

  const [users] = await pool.execute(
    "SELECT id, name, email, role FROM users WHERE id = ?",
    [session.userId],
  );
  if (!users.length) {
    sessions.delete(token);
    return null;
  }
  return { ...users[0], token };
}

async function optionalAuth(req, res, next) {
  try {
    req.auth = await getAuthenticatedUser(req);
    next();
  } catch (error) {
    next(error);
  }
}

function requireAuth(req, res, next) {
  optionalAuth(req, res, () => {
    if (!req.auth) {
      return res.status(401).json({ error: "กรุณาเข้าสู่ระบบ" });
    }
    next();
  });
}

function requireAdmin(req, res, next) {
  requireAuth(req, res, () => {
    if (req.auth.role !== "admin") {
      return res.status(403).json({ error: "ต้องเป็นผู้ดูแลระบบ" });
    }
    next();
  });
}

function publicUser(user) {
  return {
    id: user.id,
    name: user.name,
    email: user.email,
    role: user.role,
  };
}

function createSession(user, res) {
  const token = randomUUID();
  sessions.set(token, {
    userId: user.id,
    expiresAt: Date.now() + SESSION_TTL_MS,
  });
  setSessionCookie(res, token);
}

async function initializeDatabase() {
  if (!/^[A-Za-z0-9_]+$/.test(MYSQL_DATABASE)) {
    throw new Error("MYSQL_DATABASE must contain only letters, numbers, or _");
  }

  if (MYSQL_CREATE_DATABASE) {
    const connection = await mysql.createConnection({
      host: MYSQL_HOST,
      port: MYSQL_PORT,
      user: MYSQL_USER,
      password: MYSQL_PASSWORD,
    });
    try {
      await connection.query(
        `CREATE DATABASE IF NOT EXISTS \`${MYSQL_DATABASE}\` CHARACTER SET utf8mb4 COLLATE utf8mb4_unicode_ci`,
      );
    } finally {
      await connection.end();
    }
  }

  pool = mysql.createPool({
    host: MYSQL_HOST,
    port: MYSQL_PORT,
    user: MYSQL_USER,
    password: MYSQL_PASSWORD,
    database: MYSQL_DATABASE,
    waitForConnections: true,
    connectionLimit: 10,
  });
  await pool.query(`
    CREATE TABLE IF NOT EXISTS app_state (
      id TINYINT UNSIGNED NOT NULL PRIMARY KEY,
      payload JSON NOT NULL,
      updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP
    ) ENGINE=InnoDB
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS users (
      id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      name VARCHAR(255) NOT NULL,
      email VARCHAR(320) NOT NULL UNIQUE,
      password_hash VARCHAR(255) NOT NULL,
      role VARCHAR(32) NOT NULL
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  const [userIdColumn] = await pool.query("SHOW COLUMNS FROM users LIKE 'id'");
  if (!userIdColumn[0].Extra.toLowerCase().includes("auto_increment")) {
    await pool.query(
      "ALTER TABLE users MODIFY id INT UNSIGNED NOT NULL AUTO_INCREMENT",
    );
  }
  const [passwordHashColumn] = await pool.query(
    "SHOW COLUMNS FROM users LIKE 'password_hash'",
  );
  if (passwordHashColumn[0]?.Type?.toLowerCase() !== "varchar(255)") {
    await pool.query(
      "ALTER TABLE users MODIFY password_hash VARCHAR(255) NOT NULL",
    );
  }
  await pool.query(`
    CREATE TABLE IF NOT EXISTS visitor_registry (
      visitor_id CHAR(36) NOT NULL PRIMARY KEY,
      first_seen TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
    ) ENGINE=InnoDB
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS chat_conversations (
      visitor_id CHAR(36) NOT NULL PRIMARY KEY,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
        ON UPDATE CURRENT_TIMESTAMP
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS chat_messages (
      id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      visitor_id CHAR(36) NOT NULL,
      sender ENUM('visitor', 'admin') NOT NULL,
      message VARCHAR(2000) NOT NULL,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      read_at TIMESTAMP NULL,
      INDEX chat_messages_visitor_id_id (visitor_id, id),
      CONSTRAINT chat_messages_conversation_fk
        FOREIGN KEY (visitor_id) REFERENCES chat_conversations(visitor_id)
        ON DELETE CASCADE
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  const [visitorCountRows] = await pool.query(
    "SELECT COUNT(*) AS total FROM visitor_registry",
  );
  totalVisitors = Number(visitorCountRows[0].total);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS ebooks (
      id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      title VARCHAR(255) NOT NULL,
      author VARCHAR(255) NOT NULL DEFAULT '',
      description TEXT NOT NULL,
      original_name VARCHAR(255) NOT NULL,
      storage_name CHAR(36) NOT NULL UNIQUE,
      file_size INT UNSIGNED NOT NULL,
      created_by INT UNSIGNED NOT NULL,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);

  const [rows] = await pool.query(
    "SELECT payload FROM app_state WHERE id = 1",
  );
  if (!rows.length) {
    let initialData = null;
    try {
      initialData = ensureVideoCollection(
        JSON.parse(await fs.readFile(DATA_FILE, "utf8")),
      );
    } catch (error) {
      if (error.code !== "ENOENT") throw error;
    }
    if (
      initialData &&
      typeof initialData === "object" &&
      !Array.isArray(initialData) &&
      !Object.prototype.hasOwnProperty.call(initialData, "videos")
    ) {
      initialData.videos = [];
    }
    if (initialData && !isValidDatabase(initialData)) {
      throw new Error("The existing JSON database has an invalid format");
    }
    if (initialData) {
      await writeDatabase(initialData);
      console.log("Imported existing data/database.json into MySQL.");
    }
    return;
  }

  const database = ensureVideoCollection(
    typeof rows[0].payload === "string"
      ? JSON.parse(rows[0].payload)
      : rows[0].payload,
  );
  const [users] = await pool.query("SELECT id FROM users LIMIT 1");
  if (!users.length && Array.isArray(database.users) && database.users.length) {
    if (!isValidDatabase(database)) {
      throw new Error("The existing MySQL app_state has an invalid format");
    }
    await writeDatabase(database);
    console.log("Migrated MySQL app_state users into the users table.");
  } else if (Array.isArray(database.users) && database.users.length) {
    delete database.users;
    await pool.execute("UPDATE app_state SET payload = ? WHERE id = 1", [
      JSON.stringify(database),
    ]);
  }
}

app.get("/api/visitors/stream", async (req, res, next) => {
  try {
    const activeStreams = [...visitorStreams.values()].reduce(
      (count, connections) => count + connections.size,
      0,
    );
    if (activeStreams >= MAX_VISITOR_STREAMS) {
      return res.status(503).json({ error: "ขณะนี้มีผู้ใช้งานเต็มจำนวน" });
    }

    let visitorId = getCookie(req, VISITOR_COOKIE);
    if (
      !/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(
        visitorId,
      )
    ) {
      visitorId = randomUUID();
      const secure = process.env.NODE_ENV === "production" ? "; Secure" : "";
      res.append(
        "Set-Cookie",
        `${VISITOR_COOKIE}=${visitorId}; HttpOnly; Path=/; SameSite=Lax; Max-Age=31536000${secure}`,
      );
    }

    const [insertResult] = await pool.execute(
      "INSERT IGNORE INTO visitor_registry (visitor_id) VALUES (?)",
      [visitorId],
    );
    if (insertResult.affectedRows) totalVisitors += 1;

    res.status(200).set({
      "Cache-Control": "no-cache, no-transform",
      "Content-Type": "text/event-stream; charset=utf-8",
      Connection: "keep-alive",
      "X-Accel-Buffering": "no",
    });
    res.flushHeaders();

    let connections = visitorStreams.get(visitorId);
    if (!connections) {
      connections = new Set();
      visitorStreams.set(visitorId, connections);
    }
    connections.add(res);

    const heartbeat = setInterval(() => res.write(": keep-alive\n\n"), 20000);
    heartbeat.unref();
    res.on("close", () => {
      clearInterval(heartbeat);
      connections.delete(res);
      if (!connections.size) visitorStreams.delete(visitorId);
      broadcastVisitorStats();
    });
    broadcastVisitorStats();
  } catch (error) {
    next(error);
  }
});

app.get("/api/database", async (req, res, next) => {
  try {
    res.json(await readDatabase());
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/login", async (req, res, next) => {
  const email = String(req.body?.email || "").trim().toLowerCase();
  const password = req.body?.password;
  if (!email || typeof password !== "string") {
    return res.status(400).json({ error: "กรุณากรอกอีเมลและรหัสผ่าน" });
  }

  try {
    const [users] = await pool.execute(
      "SELECT id, name, email, role, password_hash FROM users WHERE email = ?",
      [email],
    );
    const user = users[0];
    if (!user) {
      return res.status(401).json({ error: "อีเมลหรือรหัสผ่านไม่ถูกต้อง" });
    }
    const verification = await verifyPassword(password, user.password_hash);
    if (!verification.valid) {
      return res.status(401).json({ error: "อีเมลหรือรหัสผ่านไม่ถูกต้อง" });
    }
    if (verification.needsUpgrade) {
      const passwordHash = await hashPassword(password);
      await pool.execute("UPDATE users SET password_hash = ? WHERE id = ?", [
        passwordHash,
        user.id,
      ]);
    }
    createSession(user, res);
    res.json({ user: publicUser(user) });
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/register", async (req, res, next) => {
  const name = String(req.body?.name || "").trim();
  const email = String(req.body?.email || "").trim().toLowerCase();
  const password = req.body?.password;
  if (!name || name.length > 255) {
    return res.status(400).json({ error: "กรุณากรอกชื่อไม่เกิน 255 ตัวอักษร" });
  }
  if (!/^\S+@\S+\.\S+$/.test(email) || email.length > 320) {
    return res.status(400).json({ error: "รูปแบบอีเมลไม่ถูกต้อง" });
  }
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }

  try {
    const passwordHash = await hashPassword(password);
    const [result] = await pool.execute(
      `INSERT INTO users (name, email, password_hash, role)
       VALUES (?, ?, ?, 'student')`,
      [name, email, passwordHash],
    );
    const user = { id: result.insertId, name, email, role: "student" };
    createSession(user, res);
    res.status(201).json({ user });
  } catch (error) {
    if (error.code === "ER_DUP_ENTRY") {
      return res.status(409).json({ error: "อีเมลนี้ถูกใช้สมัครแล้ว" });
    }
    next(error);
  }
});

app.post("/api/auth/forgot", async (req, res, next) => {
  const email = String(req.body?.email || "").trim().toLowerCase();
  if (!email) {
    return res.status(400).json({ error: "กรุณากรอกอีเมล" });
  }

  try {
    const [users] = await pool.execute(
      "SELECT id FROM users WHERE email = ?",
      [email],
    );
    const response = {
      sent: true,
      message: "หากอีเมลนี้มีในระบบ จะได้รับรหัสยืนยันการรีเซ็ต",
    };

    if (users.length) {
      const code = String(randomInt(100000, 1000000));
      passwordResetRequests.set(email, {
        userId: users[0].id,
        codeHash: createHash("sha256").update(code).digest("hex"),
        expiresAt: Date.now() + RESET_TTL_MS,
        attempts: 0,
      });
      console.log(`Password reset code for ${email}: ${code}`);
      if (DEMO_PASSWORD_RESET) response.resetCode = code;
    }

    res.json(response);
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/reset-password", async (req, res, next) => {
  const email = String(req.body?.email || "").trim().toLowerCase();
  const code = String(req.body?.code || "").trim();
  const password = req.body?.password;

  if (!email || !/^\d{6}$/.test(code)) {
    return res.status(400).json({ error: "กรุณากรอกอีเมลและรหัสยืนยัน 6 หลัก" });
  }
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }

  const request = passwordResetRequests.get(email);
  if (!request || request.expiresAt <= Date.now()) {
    if (request) passwordResetRequests.delete(email);
    return res.status(400).json({ error: "รหัสยืนยันไม่ถูกต้องหรือหมดอายุ" });
  }
  if (request.attempts >= 5) {
    passwordResetRequests.delete(email);
    return res.status(429).json({ error: "ยืนยันรหัสเกินจำนวนที่กำหนด กรุณาขอรหัสใหม่" });
  }

  const suppliedHash = createHash("sha256").update(code).digest();
  const storedHash = Buffer.from(request.codeHash, "hex");
  if (!timingSafeEqual(suppliedHash, storedHash)) {
    request.attempts += 1;
    return res.status(400).json({ error: "รหัสยืนยันไม่ถูกต้อง" });
  }

  try {
    const passwordHash = await hashPassword(password);
    await pool.execute(
      "UPDATE users SET password_hash = ? WHERE id = ?",
      [passwordHash, request.userId],
    );
    passwordResetRequests.delete(email);
    res.json({ reset: true });
  } catch (error) {
    next(error);
  }
});

app.get("/api/auth/session", optionalAuth, (req, res) => {
  res.json({ user: req.auth ? publicUser(req.auth) : null });
});

app.post("/api/auth/logout", (req, res) => {
  const token = getSessionToken(req);
  if (token) sessions.delete(token);
  res.setHeader(
    "Set-Cookie",
    `${SESSION_COOKIE}=; HttpOnly; Path=/; SameSite=Strict; Max-Age=0`,
  );
  res.status(204).end();
});

app.put("/api/auth/password", requireAuth, async (req, res, next) => {
  const password = req.body?.password;
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }
  try {
    const passwordHash = await hashPassword(password);
    await pool.execute("UPDATE users SET password_hash = ? WHERE id = ?", [
      passwordHash,
      req.auth.id,
    ]);
    res.json({ saved: true });
  } catch (error) {
    next(error);
  }
});

app.put("/api/database", optionalAuth, async (req, res, next) => {
  const database = ensureVideoCollection(req.body);
  if (!isValidDatabase(database)) {
    return res.status(400).json({ error: "รูปแบบฐานข้อมูลไม่ถูกต้อง" });
  }

  try {
    if (!req.auth) {
      const [rows] = await pool.query("SELECT id FROM app_state WHERE id = 1");
      if (rows.length) {
        return res.status(401).json({ error: "กรุณาเข้าสู่ระบบ" });
      }
      await writeDatabase(database);
      return res.json({ saved: true });
    }

    if (req.auth.role === "admin") {
      await writeDatabase(database);
    } else {
      const current = await readDatabase();
      const userPrefix = `${req.auth.id}:`;
      const progress = { ...current.prog };
      for (const key of Object.keys(progress)) {
        if (key.startsWith(userPrefix)) delete progress[key];
      }
      for (const [key, value] of Object.entries(database.prog)) {
        if (key.startsWith(userPrefix)) progress[key] = value;
      }
      const state = {
        ...current,
        me: 0,
        prog: progress,
        res: [
          ...current.res.filter((result) => result.u !== req.auth.id),
          ...database.res.filter((result) => result.u === req.auth.id),
        ],
        certs: [
          ...current.certs.filter((certificate) => certificate.u !== req.auth.id),
          ...database.certs.filter(
            (certificate) => certificate.u === req.auth.id,
          ),
        ],
      };
      await writeDatabase(state);
    }
    res.json({ saved: true });
  } catch (error) {
    next(error);
  }
});

app.get("/api/ebooks", async (req, res, next) => {
  try {
    const [ebooks] = await pool.query(
      `SELECT id, title, author, description, original_name, file_size, created_at
       FROM ebooks ORDER BY created_at DESC, id DESC`,
    );
    res.json(ebooks);
  } catch (error) {
    next(error);
  }
});

app.post(
  "/api/ebooks",
  requireAdmin,
  express.raw({ type: "application/pdf", limit: "20mb" }),
  async (req, res, next) => {
    const title = String(req.query.title || "").trim();
    const author = String(req.query.author || "").trim();
    const description = String(req.query.description || "").trim();
    const originalName = String(req.query.name || "")
      .split(/[\\/]/)
      .pop()
      .replace(/[\u0000-\u001f\u007f]/g, "")
      .slice(0, 255);
    if (
      !title ||
      title.length > 255 ||
      author.length > 255 ||
      description.length > 5000
    ) {
      return res.status(400).json({ error: "กรุณากรอกข้อมูล E-book ให้ถูกต้อง" });
    }
    if (!originalName.toLowerCase().endsWith(".pdf")) {
      return res.status(400).json({ error: "รองรับเฉพาะไฟล์ PDF" });
    }
    if (
      !Buffer.isBuffer(req.body) ||
      req.body.length < 5 ||
      req.body.subarray(0, 5).toString("ascii") !== "%PDF-"
    ) {
      return res.status(400).json({ error: "ไฟล์ไม่ใช่เอกสาร PDF ที่ถูกต้อง" });
    }

    const storageName = randomUUID();
    const filePath = path.join(EBOOK_DIR, `${storageName}.pdf`);
    try {
      await fs.mkdir(EBOOK_DIR, { recursive: true });
      await fs.writeFile(filePath, req.body, { flag: "wx" });
      try {
        const [result] = await pool.execute(
          `INSERT INTO ebooks
            (title, author, description, original_name, storage_name, file_size, created_by)
           VALUES (?, ?, ?, ?, ?, ?, ?)`,
          [
            title,
            author,
            description,
            originalName,
            storageName,
            req.body.length,
            req.auth.id,
          ],
        );
        res.status(201).json({
          id: result.insertId,
          title,
          author,
          description,
          original_name: originalName,
          file_size: req.body.length,
        });
      } catch (error) {
        await fs.unlink(filePath).catch((cleanupError) => {
          if (cleanupError.code !== "ENOENT") {
            console.error("Could not remove an unregistered E-book file.", cleanupError);
          }
        });
        throw error;
      }
    } catch (error) {
      next(error);
    }
  },
);

app.get("/api/ebooks/:id/file", requireAuth, async (req, res, next) => {
  const id = Number(req.params.id);
  if (!Number.isSafeInteger(id) || id < 1) {
    return res.status(400).json({ error: "รหัส E-book ไม่ถูกต้อง" });
  }

  try {
    const [ebooks] = await pool.execute(
      "SELECT id, title, original_name, storage_name FROM ebooks WHERE id = ?",
      [id],
    );
    const ebook = ebooks[0];
    if (!ebook) return res.status(404).json({ error: "ไม่พบ E-book" });
    if (!/^[0-9a-f-]{36}$/i.test(ebook.storage_name)) {
      throw new Error("Invalid E-book storage name in the database");
    }

    const filename = `${id}.pdf`;
    const encodedName = encodeURIComponent(ebook.original_name);
    res.set({
      "Cache-Control": "private, no-store",
      "Content-Disposition": `${req.query.download === "1" ? "attachment" : "inline"}; filename="${filename}"; filename*=UTF-8''${encodedName}`,
      "Content-Type": "application/pdf",
      "X-Content-Type-Options": "nosniff",
    });
    res.sendFile(
      path.join(EBOOK_DIR, `${ebook.storage_name}.pdf`),
      (error) => {
        if (error) next(error);
      },
    );
  } catch (error) {
    next(error);
  }
});

app.delete("/api/ebooks/:id", requireAdmin, async (req, res, next) => {
  const id = Number(req.params.id);
  if (!Number.isSafeInteger(id) || id < 1) {
    return res.status(400).json({ error: "รหัส E-book ไม่ถูกต้อง" });
  }

  try {
    const [ebooks] = await pool.execute(
      "SELECT storage_name FROM ebooks WHERE id = ?",
      [id],
    );
    if (!ebooks.length) return res.status(404).json({ error: "ไม่พบ E-book" });
    if (!/^[0-9a-f-]{36}$/i.test(ebooks[0].storage_name)) {
      throw new Error("Invalid E-book storage name in the database");
    }
    await pool.execute("DELETE FROM ebooks WHERE id = ?", [id]);
    await fs.unlink(path.join(EBOOK_DIR, `${ebooks[0].storage_name}.pdf`))
      .catch((error) => {
        if (error.code !== "ENOENT") throw error;
      });
    res.json({ deleted: true });
  } catch (error) {
    next(error);
  }
});

app.get(["/", "/index.html"], (req, res) => {
  res.sendFile(path.join(__dirname, "index.html"));
});
app.get("/lernhub.html", (req, res) => {
  res.sendFile(path.join(__dirname, "lernhub.html"));
});
app.use("/css", express.static(path.join(__dirname, "css")));
app.use("/js", express.static(path.join(__dirname, "js")));
app.use("/images", express.static(path.join(__dirname, "images")));

app.use((error, req, res, next) => {
  console.error(error);
  if (res.headersSent) return next(error);
  res.status(error.type === "entity.too.large" ? 413 : 500).json({
    error:
      error.type === "entity.too.large"
        ? "ข้อมูลมีขนาดใหญ่เกินกำหนด"
        : "เกิดข้อผิดพลาดภายในเซิร์ฟเวอร์",
  });
});

async function start() {
  await initializeDatabase();
  app.listen(PORT, "127.0.0.1", () => {
    console.log(
      `Botany server is running at http://127.0.0.1:${PORT} using MySQL database "${MYSQL_DATABASE}".`,
    );
  });
}

if (require.main === module) {
  start().catch((error) => {
    console.error("Could not start the MySQL database server.", error);
    process.exitCode = 1;
  });
}

module.exports = { app, hashPassword, initializeDatabase, verifyPassword };
