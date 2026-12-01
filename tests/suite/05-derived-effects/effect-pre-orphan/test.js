import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "Calling $effect.pre when no effect is running throws effect_orphan",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_orphan',
	test({ module }) {
		module.create();
	}
});
