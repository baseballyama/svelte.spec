import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.children-invalid'],
	description: 'When the parent uses let: on a component, the children prop throws invalid_default_snippet when rendered',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'invalid_default_snippet'
});
