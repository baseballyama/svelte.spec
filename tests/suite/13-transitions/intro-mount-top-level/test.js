import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.mount-option', 'transition.intro.hydrate-option', 'transition.intro.local', 'transition.intro.global', 'transition.intro.after-mount'],
	description: 'mount plays intros by default (global ones, and local ones not inside a block); hydrate plays none by default; later updates play intros in both cases',
	kind: 'runtime',
	html: '<button>toggle</button><p class="top"></p><p class="local"></p><p class="global"></p>',

	test({ target, assert, flushSync, logs, mode }) {
		if (mode === 'client') {
			assert.deepEqual([...logs].sort(), ['global', 'top']);
		} else {
			assert.deepEqual(logs, []);
		}

		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['global', 'local']);
	}
});
