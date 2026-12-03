import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.input-clear', 'attr.spread.removed', 'attr.spread.value'],
	description: 'On an input with a spread attribute, a value or checked that becomes undefined after having been set clears the value property (empty String) and the checkedness (false), keeping the default value and default checkedness; one that is undefined from the start leaves the default value and checkedness',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [clear, set] = target.querySelectorAll('button');
		const [t1, c1, t2, c2, t3, c3, t4, c4] = target.querySelectorAll('input');
		// a value or checked that is undefined from the start leaves the default
		assert.deepEqual([t4.value, c4.checked], ['e', true]);
		assert.deepEqual([t1.value, c1.checked, t2.value, c2.checked, t3.value, c3.checked], ['v', true, 'v', true, 'v', true]);
		clear.click();
		flushSync();
		assert.deepEqual([t1.value, c1.checked, t2.value, c2.checked, t3.value, c3.checked], ['', false, '', false, '', false]);
		assert.deepEqual([t3.defaultValue, c3.defaultChecked], ['d', true]);
		set.click();
		flushSync();
		assert.deepEqual([t1.value, c1.checked, t2.value, c2.checked, t3.value, c3.checked], ['w', true, 'w', true, 'w', true]);
	}
});
