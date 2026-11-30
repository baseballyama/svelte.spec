import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.transition'],
	description: 'An outro keeps the element in the DOM until the transition ends; an intro starts from opacity 0',
	kind: 'runtime',
	html: '<button>toggle</button><p>hello</p>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		const p = target.querySelector('p');
		assert.ok(p, 'element is kept while outroing');

		raf.tick(50);
		assert.equal(Math.round(Number(p.style.opacity) * 10) / 10, 0.5);

		raf.tick(100);
		assert.equal(target.querySelector('p'), null);

		button.click();
		flushSync();
		raf.tick(100);
		const p2 = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(Number(p2.style.opacity), 0);

		raf.tick(150);
		assert.equal(Math.round(Number(p2.style.opacity) * 10) / 10, 0.5);

		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>hello</p>');
	}
});
