import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.siblings', 'effect.order.component'],
	description: 'An effect created while a template expression is evaluated runs before a top-level $effect of the same component, even one written earlier in the instance script, because top-level effects are deferred until the template has been created. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>x</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['template effect', 'top-level effect']);
	}
});
