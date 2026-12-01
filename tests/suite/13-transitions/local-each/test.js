import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.outro.wait'],
	description: 'Local transitions of each items play when the each block adds or removes items, not when the each block is created or removed by an enclosing block',
	kind: 'runtime',
	html: '<button>show</button><button>push</button><button>shift</button><button>clear</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [show, push, shift, clear] = target.querySelectorAll('button');
		const step = (/** @type {HTMLElement} */ button) => {
			logs.length = 0;
			button.click();
			flushSync();
			return [...logs].sort();
		};

		assert.deepEqual(step(show), []);
		assert.deepEqual(step(push), ['c both']);
		raf.tick(100);
		assert.deepEqual(step(shift), ['a both']);
		assert.equal(target.querySelectorAll('p').length, 3);
		raf.tick(200);
		assert.equal(target.querySelectorAll('p').length, 2);
		assert.deepEqual(step(clear), ['b both', 'c both', 'empty both']);
		raf.tick(300);
		assert.deepEqual(step(show), []);
		assert.equal(target.querySelectorAll('p').length, 0);
	}
});
