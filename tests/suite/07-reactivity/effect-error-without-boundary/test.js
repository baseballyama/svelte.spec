import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary'],
	description: 'An exception thrown by an effect with no error boundary around it propagates out of the flush (here flushSync); the effect runs again at the next change of its dependency, and that flush ends normally',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		assert.throws(() => flushSync(), /effect failed/);
		// the next write to the dependency of the failed run (this also completes the work of the failed flush)
		button.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 1', 'effect 2']);
	}
});
