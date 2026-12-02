import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-no-conversion', 'ce.prop.set-sync', 'ce.prop.set-before'],
	description: 'Objects and arrays assigned to the properties of Object and Array props reach the instance as the same objects, before and after the instance is created (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-object-identity');
		const obj = { a: 1 };
		el.obj = obj;
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.get().obj, obj);
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1 </p>');
		const list = [1, 2, 3];
		el.list = list;
		assert.equal(el.get().list, list);
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1 3</p>');
		assert.equal(el.getAttribute('obj'), null);
		el.remove();
	}
});
