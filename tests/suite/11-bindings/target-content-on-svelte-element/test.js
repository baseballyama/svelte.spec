import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general', 'bind.target.contenteditable'],
	description: 'Content bindings are accepted on svelte:element with a static contenteditable attribute',
	kind: 'compile',
	warnings: []
});
