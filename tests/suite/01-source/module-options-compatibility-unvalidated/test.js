import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.unrecognised'],
	description: 'A module compilation does not validate the component-only option compatibility, not even an unknown name inside it (near miss of compile-options-unrecognised-compatibility)',
	kind: 'compile',
	compileOptions: { compatibility: { bogus: 1 } },
	warnings: []
});
