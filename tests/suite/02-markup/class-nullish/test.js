import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.nullish"],
	description: "A nullish or empty computed class removes the attribute",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <div class=\"a\"></div><span></span>",
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		button.click();
		flushSync();
		assert.ok(!div.hasAttribute('class'));
		button.click();
		flushSync();
		assert.ok(!div.hasAttribute('class'));
		button.click();
		flushSync();
		assert.equal(div.getAttribute('class'), 'a');
	}
});
