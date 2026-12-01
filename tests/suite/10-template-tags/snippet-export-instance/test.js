import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.instance"],
	description: "A top-level snippet named by an instance export specifier is a property of the instance exports, whether or not it references instance state, and can be rendered by a parent (on the server bind:this is undefined, so nothing is rendered)",
	kind: "runtime",
	html: "<p>function function</p><b>x</b><i>1</i>",
	ssrHtml: ""
});
