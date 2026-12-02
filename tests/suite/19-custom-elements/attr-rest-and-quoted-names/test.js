import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.name-configured', 'ce.attr.name-default', 'ce.attr.change'],
	description: 'Ported from custom-elements-samples/props-rune-attributes: a configured attribute sets a prop only reachable through the rest element, and a quoted prop name is its own attribute name; both are observed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-rest-quoted foo-bar="1" bar="2" b-az="3"></ce-t-rest-quoted>';
		await Promise.resolve();
		const el = host.firstChild;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1</p><p>2</p><p>3</p>');
		el.setAttribute('foo-bar', 'x');
		el.setAttribute('b-az', 'y');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>x</p><p>2</p><p>y</p>');
		host.remove();
	}
});
