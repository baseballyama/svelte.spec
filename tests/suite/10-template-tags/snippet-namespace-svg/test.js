import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.render.body"],
	description: "A snippet whose body consists of SVG elements creates them in the SVG namespace",
	kind: "runtime",
	html: "<svg><circle r=\"1\"></circle></svg>",

	test({ target, assert }) {
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
