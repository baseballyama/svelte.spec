import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.no-typescript"],
	description: "The module entry point does not accept TypeScript syntax",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
