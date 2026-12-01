import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.dynamic-content"],
	description: "textarea content with expressions sets the value property and updates it",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <textarea></textarea>",
	ssrHtml: "<button>go</button> <textarea>a1b</textarea>",
	test: ({ target, assert, flushSync }) => {
		const textarea = target.querySelector('textarea');
		assert.equal(textarea.value, 'a1b');
		target.querySelector('button').click();
		flushSync();
		assert.equal(textarea.value, 'a2b');
	}
});
