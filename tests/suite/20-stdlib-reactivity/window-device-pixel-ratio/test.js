import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.dpr"],
	description: "devicePixelRatio re-runs its readers when the resolution media query for the current ratio changes",
	kind: "runtime",

	test({ module: m, assert, window, flushSync }) {
		const log = [];
		const stop = m.watch(log, () => m.w.devicePixelRatio.current);
		flushSync();
		window.devicePixelRatio = 2;
		window.__specMedia.set('(resolution: 1dppx)', false);
		flushSync();
		window.devicePixelRatio = 3;
		window.__specMedia.set('(resolution: 1dppx)', false);
		flushSync();
		assert.deepEqual(log, [1, 2]);
		window.__specMedia.set('(resolution: 2dppx)', false);
		flushSync();
		assert.deepEqual(log, [1, 2, 3]);
		window.devicePixelRatio = 1;
		window.__specMedia.set('(resolution: 3dppx)', false);
		flushSync();
		assert.deepEqual(log, [1, 2, 3, 1]);
		stop();
	}
});
