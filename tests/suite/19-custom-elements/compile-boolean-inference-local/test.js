import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.boolean-inference'],
	description: 'A name listed in the props configuration without a type is of type Boolean when a variable of the instance or module script with that name is initialized with a Boolean literal, even if it is not a prop; a $state(false) initializer is not a Boolean literal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-boolean-inference-local flag="x" big="y" state="z"></ce-t-boolean-inference-local>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[true,true,"z",true,false,false]</p>');
		el.removeAttribute('flag');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[false,true,"z",true,false,false]</p>');
		host.remove();
	}
});
