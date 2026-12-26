import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.injected.detached'],
	description: 'A component mounted into an a element with an href that is not connected appends its style sheet to the head of the document, not to the element (no server mode: mount() is called from an effect, which server rendering does not run)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, document, flushSync, instance }) {
		flushSync();
		const link = /** @type {HTMLElement} */ (instance.link);
		assert.equal(link.querySelectorAll('p').length, 1);
		assert.equal(link.querySelectorAll('style').length, 0);
		assert.equal(document.head.querySelectorAll('style').length, 1);
	}
});
