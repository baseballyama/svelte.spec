import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-root-element"],
	description: "An svg element is in the SVG namespace even next to MathML elements (expected to fail on the reference in client mode, which creates it in the MathML namespace; client only: hydration is tested by ns-svg-in-math-hydrate, which passes, and server output has no namespace to check)",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["math:mathml","mi:mathml","svg:svg"]);
	}
});
