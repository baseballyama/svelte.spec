import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.change-before', 'ce.lifecycle.reconnect', 'ce.prop.get'],
	description: 'An observed attribute set while the element has no instance (after its instance was destroyed) is stored converted and is the initial value of the prop of the next instance (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-attr-after-destroy');
		el.setAttribute('n', '1');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1</p>');
		el.remove();
		await Promise.resolve();
		el.setAttribute('n', '2');
		assert.equal(el.n, 2);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>2</p>');
		el.remove();
	}
});
