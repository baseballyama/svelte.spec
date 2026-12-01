import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.scroll"],
	description: "scrollX and scrollY re-run their readers on a scroll event of window, and the listener is removed afterwards",
	kind: "runtime",

	async test({ module: m, assert, window, flushSync }) {
		const log = [];
		const stop = m.watch(log, () => `${m.w.scrollX.current},${m.w.scrollY.current}`);
		flushSync();
		window.scrollX = 5;
		window.scrollY = 7;
		flushSync();
		assert.deepEqual(log, ['0,0']);
		window.dispatchEvent(new window.Event('scroll'));
		flushSync();
		assert.deepEqual(log, ['0,0', '5,7']);
		stop();
		await new Promise((r) => setTimeout(r, 0));
		window.scrollX = 0;
		window.scrollY = 0;
		window.dispatchEvent(new window.Event('scroll'));
		flushSync();
		assert.deepEqual(log, ['0,0', '5,7']);
	}
});
