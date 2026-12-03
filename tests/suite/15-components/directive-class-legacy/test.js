import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.directive.invalid'],
	description: 'In legacy mode too, a class: directive on a component element is an error',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'component_invalid_directive' }
});
