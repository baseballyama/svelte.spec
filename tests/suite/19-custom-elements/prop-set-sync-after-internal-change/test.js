import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync', 'ce.prop.get'],
	description: 'Ported from custom-elements-samples/propagate-prop-changes: after the component changes a prop itself, the property returns the new value, and assigning the property (even to the original value) updates the instance synchronously (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-propagate-prop');
		document.body.append(el);
		await Promise.resolve();
		const button = el.shadowRoot.querySelector('button');
		assert.equal(button.textContent, '0');
		assert.equal(el.count, 0);
		button.click();
		flushSync();
		assert.equal(button.textContent, '1');
		assert.equal(el.count, 1);
		el.count = 0;
		assert.equal(button.textContent, '0');
		assert.equal(el.count, 0);
		button.click();
		flushSync();
		assert.equal(button.textContent, '1');
		assert.equal(el.count, 1);
		el.remove();
	}
});
