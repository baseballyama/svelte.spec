import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.self-reference"],
	description: "In dev mode, a derived that reads itself during its own evaluation throws derived_references_self. Client only: on the server the self-reference is not detected and the read overflows the call stack (see derived-references-self-server), and hydration would fail in the server render first",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'derived_references_self'
});
