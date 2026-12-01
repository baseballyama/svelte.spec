import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.get'],
	description: 'A prop property returns the stored value before the instance exists and the current value of the prop of the instance afterwards (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-get');
		assert.equal(el.name, undefined);
		el.setAttribute('name', 'attr');
		assert.equal(el.name, 'attr');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.name, 'attr');
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(el.name, 'internal');
		el.remove();
		await Promise.resolve();
		assert.equal(el.name, 'attr');
	}
});
