import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.xlink', 'options.fragments'],
	description: 'With fragments: "tree", static attributes are in the namespaces in which the HTML parser puts them (client only: hydration keeps the parsed attributes)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { fragments: 'tree' },
	test: ({ target, assert }) => {
		const svg = target.querySelector('svg');
		assert.equal(svg.getAttributeNS('http://www.w3.org/1999/xlink', 'href'), 'b');
		assert.equal(svg.getAttributeNS('http://www.w3.org/XML/1998/namespace', 'lang'), 'en');
		assert.equal(target.querySelector('p').getAttributeNode('xlink:href').namespaceURI, null);
	}
});
