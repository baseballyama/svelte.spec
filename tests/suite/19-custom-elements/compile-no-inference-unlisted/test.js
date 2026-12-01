import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.no-inference-unlisted'],
	description: 'A declared prop not listed in the props configuration receives attribute values as Strings even if its fallback is a Boolean (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-no-inference-unlisted open></ce-t-no-inference-unlisted>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>""</p>');
		el.setAttribute('open', 'false');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>"false"</p>');
		el.removeAttribute('open');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>null</p>');
		host.remove();
	}
});
