import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.exports'],
	description: 'Exports are getter-only properties of the element that return the export of the hosted instance, or undefined while there is none; an aliased export uses its exported name (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, instance }) {
		const descriptor = Object.getOwnPropertyDescriptor(instance.element.prototype, 'label');
		assert.equal(typeof descriptor.get, 'function');
		assert.equal(descriptor.set, undefined);

		const el = document.createElement('ce-t-exports');
		assert.equal(el.label, undefined);
		assert.equal(el.increment, undefined);
		document.body.append(el);
		assert.equal(el.label, undefined);
		await Promise.resolve();
		assert.equal(el.label, 'exported');
		assert.equal(el.increment(), 1);
		assert.equal(el.y, 5);
		assert.equal(el.x, undefined);
		assert.equal('x' in instance.element.prototype, false);
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1</p>');
		el.remove();
		await Promise.resolve();
		assert.equal(el.label, undefined);
		assert.equal(el.increment, undefined);
	}
});
