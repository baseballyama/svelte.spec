import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.server'],
	description: 'During server rendering each reactive statement runs once, in topological order, after the rest of the instance script',
	kind: 'ssr',
	html: '<p>2 3 6</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['c', 6]]);
	}
});
