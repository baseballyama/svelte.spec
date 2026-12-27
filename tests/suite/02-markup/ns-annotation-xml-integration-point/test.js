import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.foreign-breakout.render'],
	description:
		'An element inside an annotation-xml element that is an HTML integration point is rendered and updated; its namespace and its place are implementation-defined, so only its text is checked (expected failure on the client: the reference throws a TypeError)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const text = () => [...target.querySelectorAll('*')].filter((el) => el.localName === 'b').map((el) => el.textContent);
		assert.deepEqual(text(), ['0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(text(), ['1']);
	}
});
