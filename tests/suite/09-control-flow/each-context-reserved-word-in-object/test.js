import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: "A reserved word as a shorthand property of a destructuring object pattern of the context is rejected with js_parse_error (svelte validator test each-block-invalid-context-destructured-object)",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
