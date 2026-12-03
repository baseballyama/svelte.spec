import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.once", "css.injected.shadow-root"],
	description: "The style sheet is added once per document or shadow root: the document head and each of two shadow roots (with two instances each) get one copy (no server mode: mount() is called from an attachment, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client", "hydrate"],

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		flushSync();
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(/** @type {Element} */ (target.querySelector(':scope > p'))), 'rgb(255, 0, 0)');
		for (const cls of ['.one', '.two']) {
			const root = /** @type {ShadowRoot} */ (target.querySelector(cls)?.shadowRoot);
			assert.equal(root.querySelectorAll('style').length, 1);
			const ps = root.querySelectorAll('p');
			assert.equal(ps.length, 2);
			for (const p of ps) assert.equal(color(p), 'rgb(255, 0, 0)');
		}
	}
});
