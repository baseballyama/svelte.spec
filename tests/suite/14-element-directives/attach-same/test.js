import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.same"],
	description: "When the attachment expression is re-evaluated to the same function, nothing happens",
	kind: 'runtime',
	html: '<button>inc</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['evaluated', 0], 'attach', ['evaluated', 1]]);
	}
});
