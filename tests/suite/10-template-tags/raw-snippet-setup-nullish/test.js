import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.setup", "snippet.raw.render"],
	description: "A setup property that is null or undefined is not called (client only: setup is never called on the server)",
	kind: "runtime",
	modes: ["client"],
	html: "<div><b>a</b><i>b</i></div>"
});
