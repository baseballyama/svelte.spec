import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.style.nullish","attr.style.update","attr.style.server"],
	description: "A nullish style is absent and removed on update; changes replace the inline style",
	kind: "runtime",
	compileOptions: {"runes":true},
	ssrHtml: "<button>go</button> <div style=\"color: red\"></div><span></span>",
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		assert.equal(div.style.color, 'red');
		assert.ok(!target.querySelector('span').hasAttribute('style'));
		button.click();
		flushSync();
		assert.equal(div.style.color, '');
		assert.equal(div.style.display, 'none');
		button.click();
		flushSync();
		assert.ok(!div.hasAttribute('style'));
	}
});
