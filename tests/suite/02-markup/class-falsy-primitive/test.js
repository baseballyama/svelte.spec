import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.falsy-primitive"],
	description: "false and 0 are converted with ToString",
	kind: "runtime",
	html: "<div class=\"false\"></div><div class=\"0\"></div>"
});
