import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.spread","attr.spread.merge"],
	description: "A spread attribute applies the properties of an object",
	kind: "runtime",
	html: "<div a=\"1\" b=\"2\" c=\"3\"></div>"
});
