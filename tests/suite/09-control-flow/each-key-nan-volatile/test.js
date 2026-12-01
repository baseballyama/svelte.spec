import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile'],
	description: 'The two evaluations of a key are compared with strict equality, so a key that is NaN each time throws each_key_volatile in development mode (client only: keys are not evaluated on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'each_key_volatile'
});
