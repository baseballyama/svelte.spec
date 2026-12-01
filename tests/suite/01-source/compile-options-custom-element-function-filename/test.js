import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-element-function'],
	description: 'A customElement function is called with { filename } (near miss: a Boolean result is accepted)',
	kind: 'compile',
	compileOptions: {
		customElement: ({ filename }) => {
			if (typeof filename !== 'string' || !filename.endsWith('main.svelte')) throw new Error('bad filename');
			return false;
		}
	},
	warnings: []
});
