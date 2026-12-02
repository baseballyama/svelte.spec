import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.override.reset","derived.module"],
	description: "A derived whose expression is another derived can be assigned before it was ever read, in a component and at the top level of a Svelte module; the assigned value is returned by the next read (ported from runtime-runes/writable-derived-2)",
	kind: "runtime",
	html: "<p>true true</p>"
});
