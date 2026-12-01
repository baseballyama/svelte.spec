import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.outside-reaction'],
	description: 'getAbortSignal() called while no reaction is running throws get_abort_signal_outside_reaction (client only: the server returns a signal)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'get_abort_signal_outside_reaction'
});
