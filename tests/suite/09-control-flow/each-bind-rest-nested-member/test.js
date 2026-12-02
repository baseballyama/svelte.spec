import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.bind-rest'],
	description: 'A binding to a member of an identifier declared by a pattern nested in a rest element emits bind_invalid_each_rest in runes mode',
	kind: 'compile-warning',
	warnings: ['bind_invalid_each_rest']
});
