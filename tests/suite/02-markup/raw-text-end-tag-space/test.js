import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.raw-text.unterminated"],
	description: "The raw text end tag must be exactly `</style>`",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
