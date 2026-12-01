import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.server.escape","attr.server.nullish"],
	description: "Server rendering escapes attribute values and omits nullish ones",
	kind: "runtime",
	html: "<div title=\"a&quot;b&amp;c&lt;d>\"></div>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').title, 'a"b&c<d>');
	}
});
