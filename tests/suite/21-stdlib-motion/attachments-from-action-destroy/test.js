import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.destroy","lib.attachments.from-action.not-method"],
	description: "destroy is called once with no arguments, not as a method, when the element is removed or the attachment changes",
	html: "<button>swap</button><button>hide</button><div></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		const [swap, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		swap.click();
		flushSync();
		assert.deepEqual(logs, [['destroy a', 0, false]]);
		hide.click();
		flushSync();
		assert.deepEqual(logs, [
			['destroy a', 0, false],
			['destroy b', 0, false]
		]);
	},
});
