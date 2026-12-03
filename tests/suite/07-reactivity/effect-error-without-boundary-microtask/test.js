import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary'],
	description: 'An exception thrown by an effect with no error boundary, in a microtask flush, is an uncaught exception (here state_unsafe_mutation rethrown from a derived the effect reads); the next change of the dependency is flushed normally',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation',
	async test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		await new Promise((r) => setTimeout(r, 10));
		// the next write to the dependency of the failed run (this also completes the work of the failed flush)
		button.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 2']);
	}
});
