import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate'],
	description: 'Duplicate keys throw each_key_duplicate when the block is first rendered (production mode; the server does not evaluate keys)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'each_key_duplicate'
});
