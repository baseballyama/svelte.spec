import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.class-directive-ignored"],
	description: "class: and style: directives are accepted on window, document and body",
	kind: 'compile',
	warnings: []
});
