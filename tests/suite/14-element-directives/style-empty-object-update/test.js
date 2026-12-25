import { defineTest } from '#harness';

const names = (root) => [...root.querySelectorAll('p')].map((el) => [...el.style]);

export default defineTest({
	spec: ['style.set', 'style.update', 'style.absent'],
	description:
		'A style: directive for a custom property whose value changes to an object with an empty String sets the property to the empty value, as on mount; the empty String removes it',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(names(target), [['--x'], ['--x']]);
		assert.equal(target.querySelector('p').style.getPropertyValue('--x').trim(), 'q');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(target), [['--x'], []]);
		assert.equal(target.querySelector('p').style.getPropertyValue('--x').trim(), '');
	}
});
