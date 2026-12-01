import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.bind-rest'],
	description: 'In legacy mode, binding to an identifier declared inside a rest element of the context emits bind_invalid_each_rest',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['bind_invalid_each_rest', 'bind_invalid_each_rest']
});
