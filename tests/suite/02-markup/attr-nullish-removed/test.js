import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.nullish-removed","attr.runtime.update"],
	description: "An attribute is removed when its value becomes null or undefined, and added back",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <div data-x=\"a\" title=\"a\"></div>",
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		button.click();
		flushSync();
		assert.ok(!div.hasAttribute('data-x'));
		assert.ok(!div.hasAttribute('title'));
		button.click();
		flushSync();
		assert.ok(!div.hasAttribute('data-x'));
		button.click();
		flushSync();
		assert.equal(div.getAttribute('data-x'), 'a');
		assert.equal(div.getAttribute('title'), 'a');
	}
});
