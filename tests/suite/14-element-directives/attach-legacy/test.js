import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.legacy"],
	description: "Attach tags work in legacy mode, including re-running when the expression changes",
	kind: 'runtime',
	html: '<button>switch</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach a', 'DIV'], 'cleanup a', ['attach b', 'DIV']]);
	}
});
