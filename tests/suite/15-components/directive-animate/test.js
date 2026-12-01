import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.directive.invalid'],
	description: 'animate: directives are not allowed on components',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
