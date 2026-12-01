import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.other-document"],
	description: "A component mounted into another document appends its style sheet to the head of that document, not of the global document (client only: mount() is called from an effect, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client"],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const doc = /** @type {Document} */ (instance.doc);
		assert.htmlEqual(doc.body.innerHTML, '<p>item</p>');
		assert.equal(doc.head.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, 0);
		assert.match(doc.head.querySelector('style').textContent, /color:\s*red/);
	}
});
