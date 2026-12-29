import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.unsafe-mutation'],
	description:
		'A logical assignment to a derived variable is a write also when it short-circuits, so it throws state_unsafe_mutation inside another derived (client only)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
