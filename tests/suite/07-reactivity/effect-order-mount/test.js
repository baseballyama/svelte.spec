import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.pre-during-init', 'reactivity.effect.user-after-mount', 'reactivity.effect.order-mount', 'reactivity.inv.effect-order'],
	description: 'On mount, $effect.pre runs synchronously while the script runs; $effect runs at the flush after the DOM exists, in tree order (child before the parent effects that follow it). Hydrate mode is omitted because the server-rendered DOM already exists when the pre effect runs',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			'parent pre 0 dom=undefined',
			'parent script',
			'child pre 0',
			'child script',
			'child effect 0',
			'child effect2 0',
			'parent effect 0 dom=0'
		]);
	}
});
