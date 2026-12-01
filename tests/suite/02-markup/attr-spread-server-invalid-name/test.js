import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.server.spread"],
	description: "Server rendering omits spread properties whose names cannot be attribute names",
	kind: "ssr",
	html: "<div e=\"4\"></div>"
});
