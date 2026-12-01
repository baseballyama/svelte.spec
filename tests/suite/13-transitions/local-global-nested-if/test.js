import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.intro.global', 'transition.outro.local', 'transition.outro.global', 'transition.modifier.local', 'transition.modifier.global'],
	description: 'Local transitions play only when their own block adds or removes them; global transitions also play when an enclosing block does',
	kind: 'runtime',
	html: '<button>outer</button><button>inner</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [outer, inner] = target.querySelectorAll('button');
		const step = (/** @type {HTMLElement} */ button) => {
			logs.length = 0;
			button.click();
			flushSync();
			return [...logs].sort();
		};

		// the inner block is created together with the outer one
		assert.deepEqual(step(outer), ['global both']);
		raf.tick(100);

		assert.deepEqual(step(inner), ['explicit-local both', 'global both', 'local both']);
		raf.tick(200);
		assert.equal(target.querySelectorAll('p').length, 0);

		assert.deepEqual(step(inner), ['explicit-local both', 'global both', 'local both']);
		raf.tick(300);

		// removing the outer block plays only the global outro; the local ones are removed with it
		assert.deepEqual(step(outer), ['global both']);
		assert.equal(target.querySelectorAll('p').length, 3);
		raf.tick(350);
		assert.equal(target.querySelectorAll('p').length, 3);
		raf.tick(400);
		assert.equal(target.querySelectorAll('p').length, 0);
	}
});
