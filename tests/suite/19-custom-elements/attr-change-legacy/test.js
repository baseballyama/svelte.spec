import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.change'],
	description: 'In legacy mode, changing or removing an observed attribute updates the prop (and reactive statements) at the next flush; removal gives null, not the initializer (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-change-legacy');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>FALLBACK</p>');
		el.setAttribute('name', 'a');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>FALLBACK</p>');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>A</p>');
		el.removeAttribute('name');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>NULL</p>');
		el.remove();
	}
});
