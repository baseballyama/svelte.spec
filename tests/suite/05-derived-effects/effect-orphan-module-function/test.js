import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "A function of a Svelte module that calls $effect, called from an event handler, throws effect_orphan",
	kind: "runtime",
	modes: ["client","hydrate"],
	runtimeError: "effect_orphan",
	test({ target }) {
		target.querySelector('button').click();
	}
});
