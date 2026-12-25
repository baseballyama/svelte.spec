import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.missing-key', 'each.keyed-determination'],
	description: 'An each block whose key expression is its index has a key expression: no animation_missing_key, although the block is unkeyed',
	kind: 'compile',
	compileOptions: { runes: true }
});
