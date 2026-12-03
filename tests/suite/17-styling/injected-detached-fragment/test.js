import { defineTest } from '#harness';
import { probe } from '../_lib/css.js';

export default defineTest({
	spec: ["css.injected.detached"],
	description: "A component mounted into a DocumentFragment appends its style sheet to the head of the fragment's node document, here a document other than the global one (no server mode: mount() is called from an effect, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client", "hydrate"],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const fragment = /** @type {DocumentFragment} */ (instance.fragment);
		const doc = /** @type {Document} */ (instance.doc);
		assert.equal(fragment.querySelectorAll('p').length, 1);
		assert.equal(fragment.querySelectorAll('style').length, 0);
		assert.equal(doc.head.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, 0);
		const css = [...doc.head.querySelectorAll('style')].map((s) => s.textContent ?? '');
		const p = /** @type {Element} */ (fragment.querySelector('p'));
		assert.equal(probe(document, css, p.outerHTML, 'p', 'color'), 'rgb(255, 0, 0)');
	}
});
