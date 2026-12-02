import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dollar-props', 'legacy.props.dollar-props'],
	description: 'A reactive statement that references $$props runs again only when a prop of its own instance changes (ported from runtime-legacy/props-reactive-only-with-change)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['ran', '1'], ['ran', '2']]);
		const [one, two] = target.querySelectorAll('button');
		one.click();
		flushSync();
		one.click();
		flushSync();
		two.click();
		flushSync();
		assert.deepEqual(logs, [['ran', '1'], ['ran', '2'], ['ran', '1'], ['ran', '1'], ['ran', '2']]);
	}
});
