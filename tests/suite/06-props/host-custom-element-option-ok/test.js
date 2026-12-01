import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: '$host() is accepted anywhere in the instance script and template of a custom element',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
