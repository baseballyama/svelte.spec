import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-element-function'],
	description: 'A customElement function returning a non-Boolean is options_invalid_value',
	kind: 'compile-error',
	compileOptions: { customElement: () => 'yes' },
	error: { code: 'options_invalid_value' }
});
