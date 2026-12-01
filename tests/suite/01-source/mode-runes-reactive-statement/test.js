import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.runes.reactive-statement"],
	description: "$: in runes mode",
	kind: 'compile-error',
	error: { code: "legacy_reactive_statement_invalid" }
});
