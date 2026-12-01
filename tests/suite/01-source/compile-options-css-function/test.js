import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.css-function"],
	description: "A css function returning \"injected\" is accepted (near miss)",
	kind: 'compile',
	compileOptions: { css: ({ filename }) => (filename.endsWith('main.svelte') ? 'injected' : 'external') },
	warnings: []
});
