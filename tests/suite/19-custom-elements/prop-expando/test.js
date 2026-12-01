import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.expando'],
	description: 'Properties outside the props definition are ordinary own properties and are not passed to the instance (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-expando');
		el.whatever = 1;
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n {}</p>');
		el.other = 2;
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n {}</p>');
		assert.ok(Object.hasOwn(el, 'whatever'));
		assert.ok(Object.hasOwn(el, 'other'));
		assert.equal(el.whatever, 1);
		el.remove();
	}
});
