import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.identity'],
	description: 'Members bound to different expressions belong to different groups; members bound to the same expression share a group',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [x, y, z] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		x.click();
		y.click();
		z.click();
		flushSync();
		assert.equal(output.textContent, '1,3|2');
	}
});
