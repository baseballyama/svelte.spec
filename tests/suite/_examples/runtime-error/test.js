import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.runtime-error'],
	description: 'Writing state inside a derived throws state_unsafe_mutation (client only: the server does not track reactivity)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
