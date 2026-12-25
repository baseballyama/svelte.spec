import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.same-value', 'ce.prop.record'],
	description: 'When the props record holds undefined and the prop has its fallback value 7, setting the attribute to "007" changes the record, so the attribute is rewritten to "7"; setting it again to a String that is converted to 7 leaves it (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-record-fallback');
		el.setAttribute('n', '5');
		document.body.append(el);
		await Promise.resolve();
		el.clear();
		flushSync();
		assert.equal(el.getAttribute('n'), '7');
		el.setAttribute('n', '007');
		flushSync();
		assert.equal(el.getAttribute('n'), '7');
		el.setAttribute('n', '0007');
		flushSync();
		assert.equal(el.getAttribute('n'), '0007');
		el.remove();
	}
});
