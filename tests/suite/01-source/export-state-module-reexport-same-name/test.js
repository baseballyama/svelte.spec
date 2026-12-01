import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.reexport-not-local","source.export.state-module-specifier"],
	description: "A re-export specifier with a from clause is not checked against a same-named reassigned local state (the reference rejects it: proposed expected failure)",
	kind: "compile",
});
