import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.path-order', 'event.delegate.after-native', 'event.delegate.capture-first', 'event.delegate.stop'],
	description: 'Legacy mode: capture handlers run first, native listeners inside the root run before delegated handlers, delegated handlers run from the target outwards, and stopPropagation stops them',
	kind: 'runtime',
	compileOptions: { runes: false },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		assert.deepEqual(logs, ['capture', 'native', 'a', 'div', 'section']);
		logs.length = 0;
		b.click();
		assert.deepEqual(logs, ['capture', 'native', 'b']);
	}
});
