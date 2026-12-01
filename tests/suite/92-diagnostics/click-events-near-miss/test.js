import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.click-events'],
	description: 'A key handler, a presentation or dynamic role, hidden elements, interactive elements, spreads and svelte:element suppress the warning',
	kind: 'compile',
	warnings: []
});
