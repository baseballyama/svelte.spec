import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.update", "html-tag.nullish", "html-tag.only-child"],
	description: "An HTML tag that is the only child of an element is updated, cleared by null and filled again (client only)",
	kind: "runtime",
	modes: ["client"],
	html: "<button>next</button><div><b>a</b>x</div>",

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		const div = target.querySelector('div');
		button.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<i>b</i>');
		button.click();
		flushSync();
		assert.equal(div.innerHTML, '');
		button.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<u>c</u>');
	}
});
