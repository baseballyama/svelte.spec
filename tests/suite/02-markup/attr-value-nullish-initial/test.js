import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-property', 'attr.runtime.default-value-plain'],
	description: 'An initially null or undefined value is not applied: the default value shows and a progress element is indeterminate; a later null empties the input (no server mode: see attr-server-default-value-nullish-value)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	test({ target, assert, flushSync }) {
		const [a, b, c] = target.querySelectorAll('input');
		const [set, clear] = target.querySelectorAll('button');
		const progress = target.querySelector('progress');
		assert.deepEqual([a.value, b.value, c.value], ['D', 'D', 'D']);
		assert.equal(progress.hasAttribute('value'), false);
		assert.equal(progress.matches(':indeterminate'), true);
		set.click();
		flushSync();
		assert.deepEqual([a.value, a.defaultValue], ['x', 'D']);
		clear.click();
		flushSync();
		assert.deepEqual([a.value, a.defaultValue], ['', 'D']);
	}
});
