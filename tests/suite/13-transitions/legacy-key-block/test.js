import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/key-block-transition-local and key-block-transition
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.run.u'],
	description: 'In legacy mode, a local transition in a key block plays its outro on the old content and its intro on the new content when the key changes, and neither when the enclosing if block changes',
	kind: 'runtime',
	html: '<button>x</button><button>y</button>',

	test({ target, assert, flushSync, raf }) {
		const [x, y] = target.querySelectorAll('button');
		const click = (/** @type {HTMLElement} */ b) => {
			b.click();
			flushSync();
		};
		click(x);
		raf.tick(0);
		assert.equal(/** @type {HTMLElement} */ (target.querySelector('div')).dataset.t, undefined);

		click(y);
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.textContent), ['1', '2']);
		const [leaving, incoming] = target.querySelectorAll('div');
		raf.tick(25);
		assert.equal(leaving.dataset.t, '0.75');
		assert.equal(leaving.dataset.u, '0.25');
		assert.equal(incoming.dataset.t, '0.25');
		assert.equal(incoming.dataset.u, '0.75');
		raf.tick(100);
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.textContent), ['2']);
		assert.equal(target.querySelector('div'), incoming);

		click(x);
		assert.htmlEqual(target.innerHTML, '<button>x</button><button>y</button>');
		click(x);
		assert.equal(/** @type {HTMLElement} */ (target.querySelector('div')).dataset.t, undefined);
	}
});
