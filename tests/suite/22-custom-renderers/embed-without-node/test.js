import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.no-node","renderer.cross.container"],
	description: "When the connection has no node, an empty text node is inserted in the host tree; the content is appended to the container",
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
