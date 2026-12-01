import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.online"],
	description: "online re-runs its readers on online and offline events of window",
	kind: "runtime",

	test({ module: m, assert, window, flushSync }) {
		const log = [];
		const stop = m.watch(log, () => m.w.online.current);
		flushSync();
		Object.defineProperty(navigator, 'onLine', { value: false, configurable: true });
		window.dispatchEvent(new window.Event('offline'));
		flushSync();
		Object.defineProperty(navigator, 'onLine', { value: true, configurable: true });
		window.dispatchEvent(new window.Event('online'));
		flushSync();
		delete navigator.onLine;
		assert.deepEqual(log, [true, false, true]);
		stop();
	}
});
