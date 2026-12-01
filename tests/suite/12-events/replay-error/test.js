import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch'],
	description: "An error event received by a server-rendered img with an onerror attribute before hydration is dispatched again after hydration. Hydrate only: the replay concerns server-rendered HTML.",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	// The harness reports every `error` event that reaches the window (also in the capture phase) as an
	// uncaught error, including the plain `error` events of this test; the test therefore ends by throwing
	// an error with a known code once its assertions have passed.
	runtimeError: 'event_test_replay_checked',
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [['onerror', 'error']]);
		throw Object.assign(new Error('checked'), { code: 'event_test_replay_checked' });
	}
});
