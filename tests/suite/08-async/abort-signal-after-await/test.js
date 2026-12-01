import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.after-await'],
	description: 'Calling getAbortSignal() after an await in an async expression throws get_abort_signal_after_await (caught by the boundary here; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed</p>');
	}
});
