import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.compile'],
	description: 'A component with state and a binding compiles without warnings',
	kind: 'compile',
	warnings: []
});
