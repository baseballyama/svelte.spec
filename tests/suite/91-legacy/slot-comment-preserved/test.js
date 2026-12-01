import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.comments'],
	description: 'With preserveComments, a comment among the children of a component element is default slot content, so the default slot is present',
	kind: 'runtime',
	compileOptions: { preserveComments: true },
	html: '<b slot="x">X</b> {"default":true,"x":true}'
});
