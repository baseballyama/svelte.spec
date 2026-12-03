import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.option-function-element"],
	description: "The runes function option is not called when svelte:options has a runes attribute",
	kind: 'compile',
	compileOptions: {
		runes: () => {
			throw new Error('runes function called');
		}
	},
	warnings: []
});
