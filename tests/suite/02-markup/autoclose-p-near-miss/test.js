import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.unclosed"],
	description: "p is not closed by a start tag that is not listed for it",
	kind: 'compile-error',
	error: { code: 'element_unclosed' }
});
