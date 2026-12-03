import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.not-outside"],
	description: "A snippet declared inside an element is not visible outside it; the name resolves to the outer snippet (client only: the server output of the reference implementation is defective here, see the NOTE of the clause and snippet-scope-not-outside-server, so server and hydrate are tested there)",
	kind: "runtime",
	modes: ["client"],
	html: "<div>inner</div><p>outer undefined</p>"
});
