import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.render"],
	description: "White space around the HTML returned by render is removed; a raw snippet without setup is valid; no getter is passed for a missing argument",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	html: "<div><b>xundefined</b></div>",
	runtimeWarnings: []
});
