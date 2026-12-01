import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.runes-mode'],
	description: 'Slot elements render slot content in runes mode too',
	kind: 'runtime',
	html: '<div>x</div><div>fb</div>'
});
