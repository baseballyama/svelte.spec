import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: 'A comment in place of the context pattern of an each block is expected_pattern',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'expected_pattern' }
});
