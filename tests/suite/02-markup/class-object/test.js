import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.object","attr.class.server"],
	description: "An object class value lists the keys with truthy values",
	kind: "runtime",
	html: "<div class=\"a c d e\"></div><div></div>"
});
