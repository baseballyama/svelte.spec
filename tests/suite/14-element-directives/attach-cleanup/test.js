import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.cleanup"],
	description: "The function returned by an attachment is called with no arguments when the element is destroyed, after its removal from the document",
	kind: 'runtime',
	html: '<button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['attach', ['cleanup', 0, false]]);
	}
});
