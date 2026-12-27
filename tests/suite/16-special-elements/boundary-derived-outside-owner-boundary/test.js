import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update-outside-derived'],
	description: 'An exception of a derived that is declared outside a boundary goes to the boundary around the owner of the derived, also when the expression that reads the derived runs because another dependency of it changed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, instance, assert, flushSync, logs }) {
		assert.htmlEqual(target.innerHTML, '<p>0 d</p>');
		instance.fail();
		flushSync();
		assert.deepEqual(logs, [['outer', 'd']]);
		assert.htmlEqual(target.innerHTML, 'outer failed');
	}
});
