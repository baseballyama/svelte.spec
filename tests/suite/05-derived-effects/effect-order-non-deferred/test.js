import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.component', 'effect.order.siblings'],
	description: 'User effects created during component initialization inside $effect.root or $effect.pre are not deferred: they run before the effects of child components and the top-level $effects of the component',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['effect in root', 'effect in pre', 'child effect', 'parent top-level effect']);
	}
});
