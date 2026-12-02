import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key-without-as'],
	description: "In legacy mode, a keyed each block without an as clause is rejected with each_key_without_as",
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'each_key_without_as' }
});
