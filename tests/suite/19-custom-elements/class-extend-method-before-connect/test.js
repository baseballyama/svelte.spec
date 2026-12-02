import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.extend', 'ce.prop.set-before', 'ce.prop.set-sync'],
	description: 'Ported from custom-elements-samples/custom-class: a method added by extend can set a prop before the instance exists, and again afterwards (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const el = document.createElement('ce-t-extend-method');
		el.updateFoo('42');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.shadowRoot.querySelector('p').textContent, '42');
		el.updateFoo('43');
		assert.equal(el.shadowRoot.querySelector('p').textContent, '43');
		el.remove();
	}
});
