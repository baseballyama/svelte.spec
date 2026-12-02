import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.no-inference-unlisted', 'ce.attr.type-string'],
	description: 'In legacy mode, an export let with a Boolean initializer that is not listed in the props configuration has no type: its attribute values are passed as Strings, and null after removal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-no-inference-legacy');
		el.setAttribute('flag', 'false');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>"false"</p>');
		el.setAttribute('flag', '');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>""</p>');
		el.removeAttribute('flag');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>null</p>');
		el.remove();
	}
});
