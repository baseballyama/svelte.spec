import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync', 'ce.prop.set-boolean'],
	description:
		'Setting a property to undefined selects the fallback value, except for a prop of type "Boolean", for which undefined is converted to false first (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-set-boolean-undefined');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true fallback</p>');
		el.text = 'x';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true x</p>');
		el.text = undefined;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true fallback</p>');
		el.on = undefined;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false fallback</p>');
		assert.equal(el.on, false);
		el.remove();
	}
});
