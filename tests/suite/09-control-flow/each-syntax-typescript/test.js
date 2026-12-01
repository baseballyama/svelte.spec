import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "With lang=\"ts\", the collection may end in a type assertion and the context may have a type annotation",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
