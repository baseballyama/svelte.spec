import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.most-recent'],
	description:
		'The replayed event is the very Event object that the element received before hydration (not a new event of the same type), for an onload attribute, a spread handler and a listener added by an action; for an element that received two load events, it is the second object. The emulation keeps the objects it fires so the handlers can compare them (the index printed is the position of the received object among the fired ones, -1 if it is a new object). Hydrate only: the replay concerns server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ assert, logs }) {
		try {
			await Promise.resolve();
			await Promise.resolve();
			assert.deepEqual(
				[...logs].sort((x, y) => (x[0] < y[0] ? -1 : 1)),
				[
					['a', 'load', 0],
					['b', 'load', 1],
					['c', 'load', 2],
					['d', 'load', 4]
				]
			);
		} finally {
			delete (/** @type {any} */ (globalThis).__event_test_fired);
		}
	}
});
