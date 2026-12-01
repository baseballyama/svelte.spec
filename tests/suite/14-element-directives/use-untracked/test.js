import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.untracked"],
	description: "State read while an action is called is not tracked: changing it does not call the action again",
	kind: 'runtime',
	html: '<button>inc</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['called', 0, 0]]);
	}
});
