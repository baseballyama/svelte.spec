import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'A fully destructured $props() in a custom element does not warn',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
