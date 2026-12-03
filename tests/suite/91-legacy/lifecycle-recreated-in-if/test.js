import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.after-update'],
	description: 'The callbacks of a destroyed instance do not run when its props would have changed; a re-created instance runs its callbacks again at initialization (client and hydrate only: the test observes updates and re-creation, which do not exist on the server, where these callbacks never run, see lifecycle-server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['before 0', 'after 0']);
		target.querySelector('.toggle').click();
		flushSync();
		target.querySelector('.inc').click();
		flushSync();
		assert.deepEqual(logs, ['before 0', 'after 0']);
		target.querySelector('.toggle').click();
		flushSync();
		assert.deepEqual(logs, ['before 0', 'after 0', 'before 1', 'after 1']);
		target.querySelector('.inc').click();
		flushSync();
		assert.deepEqual(logs, ['before 0', 'after 0', 'before 1', 'after 1', 'before 2', 'after 2']);
	}
});
