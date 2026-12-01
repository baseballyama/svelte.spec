import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.css-unused', 'options.compile.css-function'],
	description: 'A css function is not called when svelte:options has a css attribute',
	kind: 'compile',
	compileOptions: {
		css: () => {
			throw new Error('css function called');
		}
	},
	warnings: []
});
