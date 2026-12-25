import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.unknown-name'],
	description: 'A binding name that is the name of a property of Object.prototype is not in the table of bindings',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
