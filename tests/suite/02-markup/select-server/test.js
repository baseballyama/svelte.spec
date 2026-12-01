import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.server"],
	description: "Server rendering marks the matching options as selected",
	kind: "ssr",
	html: "<select><option>a</option><option selected=\"\">b</option></select><select multiple=\"\"><option selected=\"\">x</option><option>y</option><option selected=\"\">z</option></select>"
});
