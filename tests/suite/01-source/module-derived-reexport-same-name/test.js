import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.reexport-not-local","source.module.derived-invalid-export"],
	description: "In a Svelte module, a re-export specifier with a from clause is not checked against a same-named local derived (the reference rejects it: proposed expected failure)",
	kind: "compile",
});
