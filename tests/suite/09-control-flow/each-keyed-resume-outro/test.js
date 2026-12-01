import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.resume-outro'],
	description: 'When a key reappears while the content of its removed item is still outroing, the outro is aborted and that content is reused',
	kind: 'runtime',
	html: '<button>toggle</button><output><p>a</p><p>b</p></output>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const b = output.querySelectorAll('p')[1];

		button.click();
		flushSync();
		raf.tick(50);
		button.click();
		flushSync();
		raf.tick(300);
		assert.htmlEqual(output.innerHTML, '<p>a</p><p>b</p>');
		assert.equal(output.querySelectorAll('p')[1], b);
	}
});
