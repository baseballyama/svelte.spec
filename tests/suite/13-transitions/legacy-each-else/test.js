import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-each-else-block-intro, -outro and -intro-outro
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.inout.continue', 'transition.outro.wait'],
	description: 'Local transitions in the else fragment of an each block play when the list becomes empty and non-empty; an intro interrupted by the outro keeps playing',
	kind: 'runtime',
	html: '<button>clear</button><button>fill</button><p>a</p><p>b</p><p>c</p>',

	test({ target, assert, flushSync, raf }) {
		const [clear, fill] = target.querySelectorAll('button');
		clear.click();
		flushSync();
		let div = /** @type {HTMLElement} */ (target.querySelector('div'));
		raf.tick(0);
		assert.equal(div.dataset.foo, '0');
		raf.tick(200);
		assert.equal(div.dataset.foo, '0.5');
		raf.tick(400);
		assert.equal(div.dataset.foo, '1');

		raf.tick(600);
		fill.click();
		flushSync();
		raf.tick(700);
		assert.equal(div.dataset.bar, '0.75');
		raf.tick(1000);
		assert.equal(div.dataset.bar, '0');
		assert.equal(target.querySelector('div'), null);

		clear.click();
		flushSync();
		div = /** @type {HTMLElement} */ (target.querySelector('div'));
		raf.tick(1200);
		assert.equal(div.dataset.foo, '0.5');
		fill.click();
		flushSync();
		raf.tick(1300);
		assert.equal(div.dataset.foo, '0.75');
		assert.equal(div.dataset.bar, '0.75');
		raf.tick(1400);
		assert.equal(div.dataset.foo, '1');
		assert.equal(div.dataset.bar, '0.5');
		raf.tick(2000);
		assert.htmlEqual(target.innerHTML, '<button>clear</button><button>fill</button><p>a</p><p>b</p><p>c</p>');
	}
});
