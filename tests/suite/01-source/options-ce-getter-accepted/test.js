import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.ce.valid-object', 'options.ce.object-shape'],
	description: 'Getters and setters with an identifier key are accepted (near miss of options-ce-computed-key)',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
