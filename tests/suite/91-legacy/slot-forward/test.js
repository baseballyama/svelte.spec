import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.forward'],
	description: 'A slot element with a slot attribute that is a direct child of a component element forwards the outer slot into the inner component, with its fallback when the outer slot is not provided',
	kind: 'runtime',
	html: '<div><b slot="x">X</b></div><div>fb</div>'
});
