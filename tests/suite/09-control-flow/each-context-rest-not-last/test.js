import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: "A rest element that is not the last element of a nested object pattern of the context is rejected with js_parse_error (svelte validator test each-block-destructured-object-rest-comma-after)",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
