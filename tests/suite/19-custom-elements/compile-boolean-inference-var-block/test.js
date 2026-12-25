import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.boolean-inference'],
	description: 'A var declared in a nested block with a Boolean literal as initializer gives a listed name the type Boolean, as a top-level declaration does (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-boolean-inference-var-block p="x"></ce-t-boolean-inference-var-block>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>[true,false]</p>');
		host.remove();
	}
});
