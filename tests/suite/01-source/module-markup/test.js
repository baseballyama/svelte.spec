import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.javascript"],
	description: "Markup is not JavaScript",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
