import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.case","ns.server-case"],
	description: "Attribute names are lowercased on HTML elements and preserved on SVG elements",
	kind: "runtime",
	html: "<div data-x=\"a\" viewbox=\"b\"></div><svg viewBox=\"0 0 1 1\" preserveAspectRatio=\"none\"><feGaussianBlur stdDeviation=\"1\"></feGaussianBlur></svg>",
	test: ({ target, assert }) => {
		const svg = target.querySelector('svg');
		assert.equal(svg.getAttribute('preserveAspectRatio'), 'none');
		assert.equal(target.querySelector('div').getAttributeNames().join(), 'data-x,viewbox');
	}
});
