import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.self-invalidation"],
	description: "An effect that writes a value it depends on is re-run until the value no longer changes",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>3</p>',
	ssrHtml: '<p>0</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [0, 1, 2, 3]);
	}
});
