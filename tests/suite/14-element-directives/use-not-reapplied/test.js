import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.not-reapplied"],
	description: "Reassigning the binding named by a use: directive does not apply the new action; the first one stays in effect",
	kind: 'runtime',
	html: '<button>change</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['first', 'called', 0], ['first', 'update', 1]]);
	}
});
