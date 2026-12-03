import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch', 'legacy.on.forward', 'legacy.api.v4.on'],
	description: 'A dispatcher (createEventDispatcher step 3e) and a forwarding directive (DispatchComponentEvent step 2) iterate over a copy of the listener list: a listener added with $on during a dispatch is not called for that dispatch, only for the next one (no server mode: the scenario runs in onMount, which does not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['x', 'first'],
			'--',
			['x', 'first'],
			['x', 'added'],
			'--',
			['click', 'first'],
			'--',
			['click', 'first'],
			['click', 'added']
		]);
	}
});
