import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.snippet.owner","renderer.snippet.cross"],
	description: "A snippet renders with the renderer of the component that declared it, across a crossing when rendered by another renderer",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<custom-root></custom-root> <hr>',
		ssrHtml: '<hr>',
		test({ assert, target, instance, flushSync }) {
			assert.equal(serialize(target), '<custom-root><box><dom-host><em>dom a 1</em></dom-host><dom-host><p>children 1</p></dom-host></box> <dom-host><p><custom-root><own>scene</own></custom-root></p></dom-host></custom-root> <hr></hr>');
			assert.deepEqual(instance.rstate.connections.map((c) => c.kind), ['embed', 'host', 'host', 'host', 'embed']);
			instance.inc();
			flushSync();
			assert.equal(serialize(target), '<custom-root><box><dom-host><em>dom a 2</em></dom-host><dom-host><p>children 2</p></dom-host></box> <dom-host><p><custom-root><own>scene</own></custom-root></p></dom-host></custom-root> <hr></hr>');
		}
});
