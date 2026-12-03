import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.key","attach.key.server"],
	description: "A property of a spread object keyed by createAttachmentKey() is applied as an attachment and not as an attribute; the server ignores it",
	kind: 'runtime',
	html: '<button>hide</button><div class="cool">attached</div>',
	ssrHtml: '<button>hide</button><div class="cool"></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'DIV'], 'cleanup']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
