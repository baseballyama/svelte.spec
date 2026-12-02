import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "In development mode, $effect.pre called from an event handler throws effect_orphan",
	kind: "runtime",
	modes: ["client","hydrate"],
	compileOptions: {"dev":true},
	runtimeError: "effect_orphan",
	test({ target }) {
		target.querySelector('button').click();
	}
});
