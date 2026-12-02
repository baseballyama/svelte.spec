import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.top-level-ok'],
	description: 'Root-only special elements may appear in any order relative to each other, options, scripts and styles',
	kind: 'compile',
	warnings: []
});
