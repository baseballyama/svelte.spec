import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.change"],
	description: "When the attachment expression evaluates to a different function, the previous attachment is cleaned up and the new one is called",
	kind: 'runtime',
	html: '<button>switch</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['attach a', 'cleanup a', 'attach b', 'cleanup b', 'attach a']);
	}
});
