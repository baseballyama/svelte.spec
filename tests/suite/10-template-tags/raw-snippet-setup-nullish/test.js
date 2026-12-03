import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.setup", "snippet.raw.render"],
	description: "A setup property that is null or undefined is not called; on the server, where setup is never called, only the HTML is checked",
	kind: "runtime",
	html: "<div><b>a</b><i>b</i></div>"
});
