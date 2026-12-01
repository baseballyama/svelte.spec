import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.module-file"],
	description: "compileModule does not accept TypeScript",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
