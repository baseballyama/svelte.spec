import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.self-reference"],
	description: "In dev mode, a derived that reads itself during its own evaluation throws derived_references_self (client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'derived_references_self'
});
