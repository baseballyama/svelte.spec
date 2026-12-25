import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.resume', 'transition.intro.local'],
	description:
		'When content is selected again during its outro, the local intros of elements in a nested if block do not play, also when the condition of that block never changes',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		raf.tick(200);
		logs.length = 0;
		button.click();
		flushSync();
		raf.tick(250);
		assert.deepEqual(logs, []);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['direct']);
		assert.equal(target.querySelector('i').textContent, 'b');
	}
});
