import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.name-configured'],
	description: 'A configured attribute sets its prop; changes of an attribute with the prop name are then not observed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-name-configured');
		el.setAttribute('data-value', 'a');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a</p>');
		el.setAttribute('data-value', 'b');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b</p>');
		el.setAttribute('value', 'c');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b</p>');
		el.remove();
	}
});
