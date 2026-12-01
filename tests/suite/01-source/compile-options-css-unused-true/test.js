import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.css-unused'],
	description: 'css: true is not validated when svelte:options has a css attribute',
	kind: 'compile',
	compileOptions: { css: true },
	warnings: []
});
