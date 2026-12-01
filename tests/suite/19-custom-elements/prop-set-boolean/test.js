import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-boolean'],
	description: 'Non-Boolean values assigned to the property of a Boolean prop become true unless undefined or null (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-set-boolean');
		el.flag = 'yes';
		assert.equal(el.flag, true);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.flag = null;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false</p>');
		el.flag = 0;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.flag = '';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.flag = false;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false</p>');
		el.flag = undefined;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false</p>');
		el.remove();
	}
});
