import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.reactive"],
	description: "A reaction that read current re-runs when the list fires change",
	kind: "runtime",

	test({ module: m, assert, window, flushSync }) {
		const q = '(min-width: 12px)';
		const mq = new m.MediaQuery(q);
		const log = [];
		const stop = m.watch(log, () => mq.current);
		flushSync();
		window.__specMedia.set(q, true);
		flushSync();
		window.__specMedia.set(q, false);
		flushSync();
		assert.deepEqual(log, [false, true, false]);
		stop();
	}
});
