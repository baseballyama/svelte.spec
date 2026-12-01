import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.custom-elements'],
	description: 'The customElement compile option together with <svelte:options customElement> is accepted',
	kind: 'compile',
	compileOptions: { runes: true, customElement: true },
	warnings: []
});
