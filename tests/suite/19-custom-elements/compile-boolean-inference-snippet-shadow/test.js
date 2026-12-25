import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.boolean-inference', 'scope.top-level-snippet-shadows-module'],
	description: 'A module variable that a top-level snippet shadows does not give a listed name the type Boolean (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-boolean-inference-snippet-shadow x="a"></ce-t-boolean-inference-snippet-shadow>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>"a"</p><i>1</i>');
		host.remove();
	}
});
