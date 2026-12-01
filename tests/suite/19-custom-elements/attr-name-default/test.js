import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.name-default'],
	description: 'The lowercased prop name is the attribute of a prop without a configured attribute (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-attr-name-default camelProp="markup"></ce-t-attr-name-default>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>markup</p>');
		el.setAttribute('camelprop', 'set');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>set</p>');
		assert.equal(el.camelProp, 'set');
		host.remove();
	}
});
