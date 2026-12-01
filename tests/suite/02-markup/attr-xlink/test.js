import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.xlink"],
	description: "xlink: attributes are set in the XLink namespace",
	kind: "runtime",
	html: "<svg><use xlink:href=\"#a\"></use></svg>",
	test: ({ target, assert }) => {
		const use = target.querySelector('use');
		assert.equal(use.getAttributeNS('http://www.w3.org/1999/xlink', 'href'), '#a');
	}
});
