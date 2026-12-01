import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-element-function'],
	description: 'A customElement function is called and validated even when svelte:options has a customElement attribute',
	kind: 'compile-error',
	compileOptions: { customElement: () => 1 },
	error: { code: 'options_invalid_value' }
});
