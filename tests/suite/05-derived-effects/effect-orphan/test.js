import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "Calling $effect when no effect is running and no reaction is active throws effect_orphan. Module test, client only: on the server $effect and $effect.pre are not evaluated (effect.server)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_orphan',
	test({ module }) {
		module.create();
	}
});
