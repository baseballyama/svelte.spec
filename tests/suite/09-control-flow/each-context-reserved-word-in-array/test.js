import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: "A reserved word inside a destructuring array pattern of the context is rejected with js_parse_error (svelte validator test each-block-invalid-context-destructured)",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
