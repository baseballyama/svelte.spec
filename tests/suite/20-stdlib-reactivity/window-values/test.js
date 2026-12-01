import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.value"],
	description: "current returns the live value of the window property, also outside a reaction",
	kind: "runtime",

	test({ module: m, assert, window }) {
		const props = ['scrollX', 'scrollY', 'innerWidth', 'innerHeight', 'outerWidth', 'outerHeight', 'screenLeft', 'screenTop', 'devicePixelRatio'];
		for (const p of props) {
			const saved = window[p];
			window[p] = 37;
			assert.equal(m.w[p].current, 37, p);
			window[p] = saved;
			assert.equal(m.w[p].current, saved, p);
		}
		Object.defineProperty(navigator, 'onLine', { value: false, configurable: true });
		assert.equal(m.w.online.current, false);
		delete navigator.onLine;
		assert.equal(m.w.online.current, navigator.onLine);
	}
});
