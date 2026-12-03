import { defineTest } from '#harness';
import { probe } from '../_lib/css.js';

export default defineTest({
	spec: ["css.injected.detached"],
	description: "A component mounted into an element that is not connected appends its style sheet to the head of that element's node document: the global document for an element it created, another document for an element created by that document (no server mode: mount() is called from an effect, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client", "hydrate"],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const detached = /** @type {HTMLElement} */ (instance.detached);
		const foreign = /** @type {HTMLElement} */ (instance.foreign);
		const doc = /** @type {Document} */ (instance.doc);
		assert.htmlEqual(detached.innerHTML, '<p>item</p>');
		assert.htmlEqual(foreign.innerHTML, '<p>item</p>');
		assert.equal(detached.querySelectorAll('style').length, 0);
		assert.equal(foreign.querySelectorAll('style').length, 0);
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(doc.head.querySelectorAll('style').length, 1);
		for (const [d, el] of /** @type {const} */ ([[document, detached], [doc, foreign]])) {
			const css = [.../** @type {Document} */ (d).head.querySelectorAll('style')].map((s) => s.textContent ?? '');
			assert.equal(probe(document, css, el.innerHTML, 'p', 'color'), 'rgb(255, 0, 0)');
		}
	}
});
