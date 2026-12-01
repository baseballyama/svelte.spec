import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.resume-outro'],
	description: 'Selecting a branch again while its content is outroing aborts the outro and keeps the existing content instead of creating new content',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		raf.tick(200);
		const p = output.querySelector('p');

		button.click();
		flushSync();
		raf.tick(250);
		assert.equal(output.querySelector('p'), p);

		button.click();
		flushSync();
		raf.tick(500);
		assert.equal(output.querySelectorAll('p').length, 1);
		assert.equal(output.querySelector('p'), p);
	}
});
