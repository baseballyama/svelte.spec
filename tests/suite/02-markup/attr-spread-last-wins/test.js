import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.spread.merge"],
	description: "The last attribute or spread property with a name wins",
	kind: "runtime",
	html: "<div a=\"spread\" b=\"after\"></div>"
});
