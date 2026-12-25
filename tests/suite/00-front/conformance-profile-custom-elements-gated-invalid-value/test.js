import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.custom-elements.gated'],
	description: 'Without the customElement compile option, a customElement attribute whose value is not valid is still an early error',
	kind: 'compile-error',
	error: { code: 'svelte_options_invalid_tagname' }
});
