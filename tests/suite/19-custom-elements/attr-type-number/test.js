import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-number'],
	description: 'Attribute values of Number props are converted with ToNumber, null after removal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-type-number');
		el.setAttribute('n', '1.5');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>number 1.5</p>');
		el.setAttribute('n', '');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>number 0</p>');
		el.setAttribute('n', 'x');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>number null</p>');
		assert.ok(Number.isNaN(el.n));
		el.removeAttribute('n');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>object null</p>');
		el.remove();
	}
});
