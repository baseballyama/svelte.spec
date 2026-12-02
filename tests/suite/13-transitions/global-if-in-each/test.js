import { defineTest } from '#harness';

const texts = (/** @type {Element} */ target) => [...target.querySelectorAll('div')].map((d) => d.textContent);

// ported from svelte/tests/runtime-legacy/samples/transition-js-if-block-in-each-block-bidi, -2 and -3
export default defineTest({
	spec: ['transition.intro.global', 'transition.outro.global', 'transition.reverse.outro-to-intro'],
	description: 'Global transitions of if blocks inside an each block play on mount and when a condition changes; an element selected again during its outro is kept',
	kind: 'runtime',
	ssrHtml: '<button>dec</button><button>inc</button><div>1</div><div>2</div><div>3</div><div>4</div><div>5</div>',

	test({ target, assert, flushSync, raf, mode }) {
		const [dec, inc] = target.querySelectorAll('button');
		const divs = /** @type {NodeListOf<HTMLElement>} */ (target.querySelectorAll('div'));
		raf.tick(0);
		assert.equal(divs[0].dataset.t, mode === 'client' ? '0' : undefined);
		raf.tick(100);
		dec.click();
		flushSync();
		raf.tick(150);
		assert.equal(divs[4].dataset.t, '0.5');
		inc.click();
		flushSync();
		raf.tick(175);
		assert.equal(divs[4].dataset.t, '0.75');
		assert.equal(target.querySelectorAll('div')[4], divs[4]);
		dec.click();
		flushSync();
		raf.tick(300);
		assert.deepEqual(texts(target), ['1', '2', '3', '4']);
	}
});
