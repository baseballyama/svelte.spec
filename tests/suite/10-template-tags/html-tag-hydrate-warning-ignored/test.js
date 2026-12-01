import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.hydrate.warning"],
	description: "A svelte-ignore comment suppresses hydration_html_changed",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	html: "<div><i>server</i></div>",
	runtimeWarnings: []
});
