import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.css-unused'],
	description: 'An unknown css value is not validated when svelte:options has a css attribute',
	kind: 'compile',
	compileOptions: { css: 'inline' },
	warnings: []
});
