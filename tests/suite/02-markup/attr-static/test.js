import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.static"],
	description: "Static and boolean (valueless) attributes are set as given",
	kind: "runtime",
	html: "<div a=\"x\" b=\"\" data-c=\"\"></div>"
});
