import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default', 'legacy.slot.props'],
	description: "A slot element inside a top-level snippet that refers to nothing else of the instance renders the slot content of the instance",
	kind: 'runtime',
	html: '<b>1</b>',
});
