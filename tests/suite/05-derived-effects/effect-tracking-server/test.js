import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking","effect.server"],
	description: "During server rendering $effect.tracking() is false",
	kind: 'runtime',
	kind: 'ssr',
	html: '<p>false</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [false]);
	}
});
