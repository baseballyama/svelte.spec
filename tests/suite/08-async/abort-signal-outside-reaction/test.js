import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.outside-reaction'],
	description: 'On the client, calling getAbortSignal() outside an effect or derived throws get_abort_signal_outside_reaction (client only: event handlers do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'get_abort_signal_outside_reaction',

	test({ target }) {
		target.querySelector('button').click();
	}
});
