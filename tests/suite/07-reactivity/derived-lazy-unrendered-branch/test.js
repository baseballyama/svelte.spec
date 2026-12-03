import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.lazy', 'reactivity.derived.unread-not-evaluated'],
	description: 'A derived read only in a branch that is not rendered is never evaluated, whatever is written to its dependencies; it is evaluated once when the branch appears',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [inc, show] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, []);
		show.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate 2']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '4');
	}
});
