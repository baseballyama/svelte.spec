import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.change'],
	description: 'Changing an observed attribute updates the prop at the next flush, not synchronously (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-change');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>fallback</p>');
		el.setAttribute('name', 'a');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>fallback</p>');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a</p>');
		el.setAttribute('name', 'b');
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b</p>');
		el.removeAttribute('name');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>fallback</p>');
		el.remove();
	}
});
