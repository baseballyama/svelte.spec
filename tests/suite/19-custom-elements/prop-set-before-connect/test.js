import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-before'],
	description: 'Prop properties set before the element is connected are stored and used as the initial props, unconverted (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-set-before');
		const items = [1, 2];
		el.items = items;
		el.label = 'list';
		assert.equal(el.items, items);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>list: 1,2</p>');
		assert.equal(el.items, items);
		el.remove();
	}
});
