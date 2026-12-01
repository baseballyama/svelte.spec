import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.not-outside"],
	description: "A snippet declared inside an element is not visible outside it; the name resolves to the outer snippet (client; see snippet-scope-not-outside-server for the server)",
	kind: "runtime",
	modes: ["client"],
	html: "<div>inner</div><p>outer undefined</p>"
});
