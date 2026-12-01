import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.server"],
	description: "Server rendering applies the same white space processing",
	kind: "ssr",
	testServer: ({ html, assert }) => {
		assert.equal(html.replace(/<!--[^>]*-->/g, ''), '<div><b>a</b> <b>b</b></div> <p>x  y</p>');
	}
});
