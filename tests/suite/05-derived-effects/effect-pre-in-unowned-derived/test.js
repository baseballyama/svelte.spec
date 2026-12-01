import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.unowned-derived"],
	description: "Calling $effect.pre while evaluating a derived that was created outside any effect throws effect_in_unowned_derived",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'effect_in_unowned_derived',
	test({ module }) {
		const read = module.create();
		read();
	}
});
