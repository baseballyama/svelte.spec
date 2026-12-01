import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.mount-option', 'transition.intro.after-mount'],
	description: 'mount with intro: false plays no intro for the content it creates, local or global; later updates play intros',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [mountButton, unmountButton] = target.querySelectorAll('button');
		mountButton.click();
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 2);
		assert.deepEqual(logs, []);

		const toggle = /** @type {HTMLElement} */ (target.querySelector('div button'));
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['global']);

		unmountButton.click();
		flushSync();
	}
});
