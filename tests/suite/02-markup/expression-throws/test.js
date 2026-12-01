import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.throws"],
	description: "An exception in an expression propagates from instantiation to the nearest error boundary (client only: server boundaries are specified elsewhere)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"runes":true},
	html: "<span>boom</span>"
});
