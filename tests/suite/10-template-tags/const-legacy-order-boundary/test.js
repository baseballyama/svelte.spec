import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.legacy-order"],
	description: "In legacy mode, a const tag that is a direct child of svelte:boundary can reference a const tag that follows it",
	kind: "runtime",
	compileOptions: {"runes":false},
	html: "<p>2</p>"
});
