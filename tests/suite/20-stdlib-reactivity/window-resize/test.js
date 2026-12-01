import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.resize"],
	description: "innerWidth, innerHeight, outerWidth and outerHeight re-run their readers on a resize event of window",
	kind: "runtime",

	test({ module: m, assert, window, flushSync }) {
		const props = ['innerWidth', 'innerHeight', 'outerWidth', 'outerHeight'];
		const saved = props.map((p) => window[p]);
		const log = [];
		const stop = m.watch(log, () => props.map((p) => m.w[p].current).join(','));
		flushSync();
		props.forEach((p, i) => (window[p] = i + 1));
		window.dispatchEvent(new window.Event('scroll'));
		flushSync();
		assert.equal(log.length, 1);
		window.dispatchEvent(new window.Event('resize'));
		flushSync();
		assert.deepEqual(log.slice(1), ['1,2,3,4']);
		props.forEach((p, i) => (window[p] = saved[i]));
		stop();
	}
});
