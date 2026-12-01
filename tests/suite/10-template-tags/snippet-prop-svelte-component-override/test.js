import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing-dynamic"],
	description: "For svelte:component, a snippet prop replaces an attribute of the same name",
	kind: "runtime",
	html: "<p>function</p>"
});
