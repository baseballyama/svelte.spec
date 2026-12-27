import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.update-signals', 'legacy.lifecycle.immutable-props'],
	description: 'beforeUpdate and afterUpdate of an immutable component share the comparison of the props: when a prop changes and changes back in the flush, both run if beforeUpdate ran in between, and a component whose callbacks did not run in between runs nothing',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [nine, two] = target.querySelectorAll('button');
		const paragraphs = () => [...target.querySelectorAll('p')].map((p) => p.textContent);
		logs.length = 0;
		nine.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after', 'before']);
		assert.deepEqual(paragraphs(), ['1', '1']);
		logs.length = 0;
		two.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after', 'only after']);
		assert.deepEqual(paragraphs(), ['2', '2']);
	}
});
