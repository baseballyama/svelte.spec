import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate'],
	description: 'Duplicate keys throw each_key_duplicate in development mode too',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_duplicate'
});
