import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.outside-reaction'],
	description: 'getAbortSignal() called from a timer callback scheduled by an effect runs outside any reaction and throws get_abort_signal_outside_reaction',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'get_abort_signal_outside_reaction',

	async test() {
		await new Promise((r) => setTimeout(r, 10));
	}
});
