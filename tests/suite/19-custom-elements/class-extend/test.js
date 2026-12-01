import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.extend'],
	description: 'extend is called once with the generated class; the class it returns is defined and stored as Component.element, and its members are available before the instance exists (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		const { element, calls } = instance.info;
		assert.equal(calls.length, 1);
		assert.equal(customElements.get('ce-t-extend'), element);
		assert.notEqual(element, calls[0]);
		assert.ok(element.prototype instanceof calls[0]);
		assert.equal(element.formAssociated, true);

		const el = document.createElement('ce-t-extend');
		el.name = 'world';
		assert.equal(el.greet(), 'hello world');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>world</p>');
		el.remove();
	}
});
