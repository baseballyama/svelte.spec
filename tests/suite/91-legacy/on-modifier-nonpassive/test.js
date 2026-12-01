import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.nonpassive'],
	description: 'The nonpassive modifier adds the listener with passive set to false (without a modifier the option is absent), so preventDefault takes effect; client and hydrate only, because the test observes the listener options',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: false },
	warnings: ['a11y_no_static_element_interactions', 'a11y_no_static_element_interactions'],
	async test({ target, assert, logs }) {
		assert.deepEqual(logs, [['touchstart', false], ['touchmove', undefined]]);
		logs.length = 0;
		await Promise.resolve();
		target.querySelector('div').dispatchEvent(new window.Event('touchstart', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [true]);
	}
});
