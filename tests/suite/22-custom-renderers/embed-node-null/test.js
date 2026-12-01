import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.no-node'],
	description: 'When embed returns a connection whose node is null, an empty text node is inserted in the DOM host tree in its place',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<div><p>a</p><p>b</p></div>',
	test({ assert, target, instance }) {
		const nodes = [...target.querySelector('div').childNodes].filter((n) => n.nodeType !== 8);
		assert.equal(nodes.length, 3);
		assert.equal(nodes[1].nodeType, 3);
		assert.equal(nodes[1].data, '');
		assert.equal(serialize(instance.shared), '<existing></existing><box></box>');
	}
});
