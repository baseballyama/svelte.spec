import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.evaluate-once", "decl.state"],
	description: "A declaration tag in a key block is evaluated again (and its state initialized again) each time the content is recreated",
	kind: "runtime",
	html: "<button>next</button><p>10 100</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>20 200</p>');
	}
});
