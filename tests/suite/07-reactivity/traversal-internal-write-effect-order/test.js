import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.order-update', 'reactivity.effect.invalidated-during-traversal'],
	description: 'A user effect that a block invalidates during the traversal (here an unkeyed each block updating the item of an existing iteration) runs in tree order with the user effects that the write itself invalidated: the effect inside the each block before the effect of the component that follows it (ported from the signals test "user effects scheduled during traversal retain tree order", user-effect variant; client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['child:0', 'sibling:0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['child:1', 'sibling:1']);
	}
});
