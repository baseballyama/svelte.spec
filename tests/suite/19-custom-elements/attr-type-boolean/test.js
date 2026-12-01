import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-boolean'],
	description: 'A Boolean prop is true while its attribute is present, whatever the value, and false when it is absent (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-type-boolean');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false</p>');
		el.setAttribute('b', 'false');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.setAttribute('b', '');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.removeAttribute('b');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false</p>');
		el.remove();
	}
});
