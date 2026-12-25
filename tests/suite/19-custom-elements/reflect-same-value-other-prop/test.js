import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.same-value', 'sec-createreflecteffect'],
	description: 'An attribute that did not change its reflected prop stays as written until another reflected prop changes: the reflect effect then writes the attributes of all reflected props (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-same-value-other');
		el.setAttribute('n', '7');
		document.body.append(el);
		await Promise.resolve();
		el.setAttribute('n', '007');
		flushSync();
		assert.equal(el.getAttribute('n'), '007');
		el.setAttribute('on', '');
		flushSync();
		assert.equal(el.getAttribute('n'), '7');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true 7</p>');
		el.remove();
	}
});
