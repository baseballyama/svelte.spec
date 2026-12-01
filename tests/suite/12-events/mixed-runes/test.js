import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.mixed"],
	description: "The mixed syntaxes error applies in runes mode",
	kind: 'compile-error',
	error: { code: 'mixed_event_handler_syntaxes' }
});
