import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.embed","renderer.cross.parent","renderer.cross.node","renderer.cross.container","renderer.cross.per-instance"],
	description: "A component that uses a custom renderer inside DOM content is rendered across a crossing created by its renderer's embed",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<div><custom-root></custom-root></div> <custom-root></custom-root> <p>after</p>',
		ssrHtml: '<div></div> <p>after</p>',
		test({ assert, target, instance }) {
			const { rstate: state } = instance;
			assert.deepEqual(state.connections.map((c) => c.kind), ['embed', 'embed']);
			const [first, second] = state.connections;
			assert.deepEqual(Object.keys(first.context).sort(), ['anchor', 'host', 'parent']);
			assert.equal(first.context.host, null);
			assert.equal(second.context.host, null);
			assert.equal(first.context.parent, target.querySelector('div'));
			assert.ok(first.context.anchor instanceof Node);
			assert.ok(second.context.parent instanceof Node);
			const roots = target.querySelectorAll('custom-root');
			assert.equal(roots[0].parentNode, target.querySelector('div'));
			assert.equal(serialize(roots[0].__root), '<box>1</box>');
			assert.equal(serialize(roots[1].__root), '<box>2</box>');
			assert.equal(serialize(target), '<div><custom-root><box>1</box></custom-root></div> <custom-root><box>2</box></custom-root> <p>after</p>');
		}
});
