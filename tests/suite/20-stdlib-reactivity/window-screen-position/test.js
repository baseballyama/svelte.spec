import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.screen"],
	description: "screenLeft and screenTop are polled once per animation frame while subscribed, and readers re-run when the value changed",
	kind: "runtime",

	async test({ module: m, assert, window, flushSync, raf }) {
		const log = [];
		const stop = m.watch(log, () => `${m.w.screenLeft.current},${m.w.screenTop.current}`);
		flushSync();
		window.screenLeft = 3;
		flushSync();
		assert.deepEqual(log, ['0,0']);
		raf.tick(16);
		assert.deepEqual(log, ['0,0', '3,0']);
		raf.tick(32);
		assert.deepEqual(log, ['0,0', '3,0']);
		window.screenTop = 4;
		raf.tick(48);
		assert.deepEqual(log, ['0,0', '3,0', '3,4']);
		stop();
		await new Promise((r) => setTimeout(r, 0));
		window.screenLeft = 0;
		window.screenTop = 0;
		raf.tick(64);
		raf.tick(80);
		assert.deepEqual(log, ['0,0', '3,0', '3,4']);
	}
});
