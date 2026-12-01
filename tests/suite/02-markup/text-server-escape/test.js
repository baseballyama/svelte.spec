import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.server.escape","text.runtime.node"],
	description: "Text containing `<` and `&` round-trips through server rendering",
	kind: "runtime",
	html: "<p>&lt;b&gt; &amp;amp;</p>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, '<b> &amp;');
	}
});
