import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.boolean-inference'],
	description: 'A prop listed in the props configuration without a type and with a Boolean fallback is converted from its attribute as a Boolean (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-boolean-inference open="false"></ce-t-boolean-inference>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[true,true]</p>');
		el.removeAttribute('open');
		el.setAttribute('active', '');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[false,true]</p>');
		el.removeAttribute('active');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[false,false]</p>');
		host.remove();
	}
});
