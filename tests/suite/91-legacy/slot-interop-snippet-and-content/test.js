import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.interop-snippet'],
	description: 'A slot that has both a snippet block of its name and other content is filled by the content, in either order; the snippet is still passed as a prop',
	kind: 'runtime',
	html: '<div><b slot="item">content 1</b></div><p>function</p><div><b slot="item">content 1</b></div><p>function</p>'
});
