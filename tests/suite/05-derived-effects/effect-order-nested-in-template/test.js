import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.siblings"],
	description: "An effect created while the template is evaluated runs after effects created by earlier $effect.pre callbacks",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
	}
});
