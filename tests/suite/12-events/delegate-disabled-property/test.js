import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.disabled'],
	description: 'Any element with a truthy disabled property (an expando on a div, a disabled fieldset) does not run its delegated handler for events from descendants; a button whose disabled attribute is toggled follows the current value',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		const click = (sel) => target.querySelector(sel).dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		click('.s1');
		click('.s2');
		click('.s3');
		assert.deepEqual(logs, ['button']);
		target.querySelector('.toggle').click();
		flushSync();
		click('.s3');
		assert.deepEqual(logs, ['button']);
		target.querySelector('.toggle').click();
		flushSync();
		click('.s3');
		assert.deepEqual(logs, ['button', 'button']);
	}
});
