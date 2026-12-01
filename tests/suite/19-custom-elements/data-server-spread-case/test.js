import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.server-spread-case"],
	description: "Server rendering keeps the case of spread attribute names on a custom element and lowercases them on other elements",
	kind: 'ssr',
	testServer({ assert, html }) {
		assert.match(html, /<ce-t-data-spread fooBar="1"/);
		assert.match(html, /<div foobar="1"/);
	},
});
