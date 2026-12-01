import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.spread.skipped","attr.server.spread"],
	description: "Functions and $$-prefixed names in a spread are not set as attributes",
	kind: "runtime",
	html: "<div c=\"x\"></div>"
});
