import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded', 'tick.applies-pending'],
	description: 'When the flush that tick() performs does not settle, effect_update_depth_exceeded propagates out of it: tick() is called before the write, so its flush runs before the microtask flush of the write, and the promise it returned rejects with the error (the test rethrows it, so that the harness checks its code; client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_update_depth_exceeded',
	async test({ target, assert, tick }) {
		const p = tick();
		target.querySelector('button').click();
		let error = null;
		try {
			await p;
		} catch (e) {
			error = e;
		}
		assert.ok(error !== null, 'the promise returned by tick() rejects');
		throw error;
	}
});
