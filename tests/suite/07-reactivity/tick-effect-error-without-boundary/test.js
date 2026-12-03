import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary', 'tick.applies-pending'],
	description: 'An exception thrown by an effect with no error boundary propagates out of the flush that tick() performs: tick() is called before the write, so its flush runs before the microtask flush of the write, and the promise it returned rejects with the exception (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		const button = target.querySelector('button');
		const p = tick();
		button.click();
		await assert.rejects(p, /effect failed/);
		assert.deepEqual(logs, ['effect 0', 'effect 1']);
		// the next write to the dependency of the failed run (this also completes the work of the failed flush)
		button.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 1', 'effect 2']);
	}
});
