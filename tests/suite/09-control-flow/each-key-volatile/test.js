import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile'],
	description: 'In development mode, a key expression that yields different values for the same item throws each_key_volatile',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_volatile'
});
