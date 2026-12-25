import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define'],
	description: 'Parentheses around the object literal of the customElement attribute are ignored (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: {},

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-parenthesized-config></ce-t-parenthesized-config>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>a</p>');
		host.remove();
	}
});
