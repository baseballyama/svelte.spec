import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.most-recent'],
	description: "An img with a use: action received a load and then an error event before hydration: only the most recent one is dispatched again, and the listeners added by the action receive it. Hydrate only: the replay concerns server-rendered HTML.",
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
		assert.deepEqual(logs, ['action error']);
		throw Object.assign(new Error('checked'), { code: 'event_test_replay_checked' });
	}
});
