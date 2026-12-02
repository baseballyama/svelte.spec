import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/mount-intro-transition
export default defineTest({
	spec: ['transition.intro.mount-option'],
	description: 'mount() called after the initial render plays global intros when intro is undefined or true, and plays none when it is false',
	kind: 'runtime',
	html: '<section></section><button>default</button><button>false</button><button>true</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [byDefault, off, on] = target.querySelectorAll('button');
		const section = /** @type {HTMLElement} */ (target.querySelector('section'));
		byDefault.click();
		flushSync();
		assert.deepEqual(logs, ['intro']);
		assert.htmlEqual(section.innerHTML, '<div style="opacity: 0;">DIV</div>');
		raf.tick(100);
		assert.htmlEqual(section.innerHTML, '<div>DIV</div>');

		off.click();
		flushSync();
		assert.deepEqual(logs, ['intro']);
		assert.htmlEqual(section.innerHTML, '<div>DIV</div>');

		on.click();
		flushSync();
		assert.deepEqual(logs, ['intro', 'intro']);
		raf.tick(200);
		off.click();
		flushSync();
	}
});
