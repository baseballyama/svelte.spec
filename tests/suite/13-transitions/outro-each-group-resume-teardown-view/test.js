import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.teardown-view', 'transition.outro.each-group-resume', 'reactivity.effect.teardown-previous-values'],
	description: 'The teardowns of an item that leaves during the update that selects another item of its outro group again see the values from before that update, not those from before the removal started',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [remove, restore] = target.querySelectorAll('button');
		remove.click();
		flushSync();
		raf.tick(50);
		assert.deepEqual(logs, []);
		assert.equal(target.querySelectorAll('p').length, 3);
		restore.click();
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 2);
		assert.deepEqual(logs, [[2, 'removal']]);
	}
});
