import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.server', 'legacy.reactive.store'],
	description: 'During server rendering, reactive statements run once after the instance script, with the store value current at that time',
	kind: 'ssr',
	html: '<p>10</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['ran', 10]]);
	}
});
