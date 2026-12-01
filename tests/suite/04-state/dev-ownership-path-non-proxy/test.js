import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation-bound"],
	description: "Mutating object.plain.x where object.plain is a class instance (not a state proxy) does not warn (development mode)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: [],

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
