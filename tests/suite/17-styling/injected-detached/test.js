import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.detached"],
	description: "A component mounted into an element that is not in a document appends its style sheet to the head of that element's node document (client only: mount() is called from an effect, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client"],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const detached = /** @type {HTMLElement} */ (instance.detached);
		assert.htmlEqual(detached.innerHTML, '<p>item</p>');
		assert.equal(detached.querySelectorAll('style').length, 0);
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.match(document.head.querySelector('style').textContent, /color:\s*red/);
	}
});
