import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.syntax"],
	description: "Debug tags with no, one and several arguments, and with a parenthesized identifier, are accepted",
	kind: "compile",
	warnings: []
});
