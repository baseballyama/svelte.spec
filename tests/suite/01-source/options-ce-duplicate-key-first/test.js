import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.ce.valid-object'],
	description: 'When a key is written twice, the first property counts: a later invalid tag is ignored',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
