import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'effect.timing.mount', 'lifecycle.onmount.timing'],
	description:
		'The effects and onMount callbacks of a component in a pending fragment that contains another await block run when the fragment is created by a flushSync() after mount (expected failure in client mode: the reference never runs them). Not in server mode: effects do not run on the server',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	async test({ target, assert, flushSync, tick, logs }) {
		flushSync();
		await tick();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>child</p><i>wait</i>');
		assert.deepEqual(logs, ['mount', 'effect']);
	}
});
