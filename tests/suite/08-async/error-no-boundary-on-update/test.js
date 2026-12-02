import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.no-boundary'],
	description: 'Without a boundary, a rejection of an async expression evaluated for an update is reported as an uncaught error (here get_abort_signal_outside_reaction, thrown by getAbortSignal() after an await of a called function)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'get_abort_signal_outside_reaction',

	async test({ target, tick }) {
		await tick();
		target.querySelector('button').click();
		await tick();
		await tick();
	}
});
