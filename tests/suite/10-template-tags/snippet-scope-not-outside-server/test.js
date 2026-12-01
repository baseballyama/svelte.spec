import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.not-outside"],
	description: "Server rendering resolves a snippet name outside the element that declares an inner snippet of the same name to the outer snippet",
	kind: "ssr",
	html: "<div>inner</div><p>outer undefined</p>"
});
