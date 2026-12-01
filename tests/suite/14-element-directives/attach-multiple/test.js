import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.multiple"],
	description: "Several attach tags, also with the same function, are applied and cleaned up independently",
	kind: 'runtime',
	html: '<button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach', 1], ['attach', 2], ['cleanup', 1], ['cleanup', 2]]);
	}
});
