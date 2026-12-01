import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.per-instance","store.sub.subscribe-once"],
	description: "Each component instance subscribes separately",
	kind: 'runtime',
	modes: ["client","hydrate"],
	html: "<p>11</p><p>11</p>",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['shared: subscribe', 'shared: subscribe']);
	}
});
