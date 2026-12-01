import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.name.optional"],
	description: "An action name with ?. applies no action and throws nothing when the object is nullish",
	kind: 'runtime',
	html: '<p></p><p>marked</p>',
	ssrHtml: '<p></p><p></p>'
});
