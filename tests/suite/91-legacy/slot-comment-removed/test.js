import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.comments', 'legacy.slot.fallback'],
	description: 'Without preserveComments, a comment is not slot content: the default slot is absent and its fallback is rendered',
	kind: 'runtime',
	html: 'fallback<b slot="x">X</b> {"x":true}'
});
