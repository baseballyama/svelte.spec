import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.noscript","markup.element.server"],
	description: "noscript is created on the client without attributes or content, and rendered with both on the server (hydrate is skipped: it adopts the server-rendered element)",
	kind: "runtime",
	modes: ["client","server"],
	html: "<noscript></noscript>",
	ssrHtml: '<noscript class="a" data-x="1"><p>no js</p></noscript>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('noscript').attributes.length, 0);
	}
});
