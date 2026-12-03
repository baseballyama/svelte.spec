import { defineTest } from '#harness';
import { probe } from '../_lib/css.js';

export default defineTest({
	spec: ["css.injected.other-document"],
	description: "A component mounted into another document appends its style sheet to the head of that document, not of the global document (no server mode: mount() is called from an effect, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client", "hydrate"],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const doc = /** @type {Document} */ (instance.doc);
		assert.htmlEqual(doc.body.innerHTML, '<p>item</p>');
		assert.equal(doc.head.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, 0);
		const css = [...doc.head.querySelectorAll('style')].map((s) => s.textContent ?? '');
		assert.equal(probe(document, css, doc.body.innerHTML, 'p', 'color'), 'rgb(255, 0, 0)');
	}
});
