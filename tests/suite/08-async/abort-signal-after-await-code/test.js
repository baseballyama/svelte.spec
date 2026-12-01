import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.after-await', 'async.error.no-boundary'],
	description: 'Without a boundary, the get_abort_signal_after_await error escapes (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'get_abort_signal_after_await',

	async test({ tick }) {
		await tick();
	}
});
