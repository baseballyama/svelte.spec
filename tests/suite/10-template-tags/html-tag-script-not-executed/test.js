import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.scripts"],
	description: "A script element inserted by an HTML tag is not executed",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert, flushSync, window }) {
		target.querySelector('button').click();
		flushSync();
		assert.ok(target.querySelector('div script'));
		assert.equal(window.__html_tag_ran, undefined);
	}
});
