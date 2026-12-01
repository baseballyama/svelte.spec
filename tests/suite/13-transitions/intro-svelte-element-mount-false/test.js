import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.mount-option'],
	description: 'mount with intro: false plays no global intro, also when the mounted component contains a svelte:element',
	kind: 'runtime',
	html: '<button>mount</button><button>unmount</button><div></div>',

	test({ target, assert, flushSync, logs }) {
		const [mountButton, unmountButton] = target.querySelectorAll('button');
		mountButton.click();
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 2);
		assert.deepEqual(logs, []);
		unmountButton.click();
		flushSync();
	}
});
