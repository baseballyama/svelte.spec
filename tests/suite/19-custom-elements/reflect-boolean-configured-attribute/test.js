import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.boolean', 'ce.reflect.attribute-name', 'ce.reflect.update', 'ce.reflect.initial'],
	description: 'Ported from custom-elements-samples/reflect-attributes-add-remove: a reflected Boolean prop with a configured attribute adds the attribute with the empty String when true and removes it when false (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-aria');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('aria-expanded'), null);
		assert.equal(el.hasAttribute('expanded'), false);
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(el.getAttribute('aria-expanded'), '');
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(el.getAttribute('aria-expanded'), null);
		el.remove();
	}
});
