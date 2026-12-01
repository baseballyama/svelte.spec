import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.key.spread"],
	description: "A property keyed by createAttachmentKey() in a spread object is applied as an attachment and produces no attribute",
	html: "<button>hide</button><div class=\"a\"></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['attached DIV']);
		const div = target.querySelector('div');
		assert.equal(div.attributes.length, 1);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['attached DIV', 'detached']);
	},
});
