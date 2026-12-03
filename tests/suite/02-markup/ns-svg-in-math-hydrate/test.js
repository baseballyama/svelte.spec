import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-root-element"],
	description: "After hydration, an svg element next to MathML elements is in the SVG namespace (hydrate only: client mode is the separate test ns-svg-in-math, an expected failure as a whole; server output has no namespace to check)",
	kind: "runtime",
	modes: ["hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["math:mathml","mi:mathml","svg:svg"]);
	}
});
