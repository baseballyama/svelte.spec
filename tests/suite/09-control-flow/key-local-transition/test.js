import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.transition', 'key.change'],
	description: 'When the key changes, the local outro of the old content and the local intro of the new content play; when an enclosing if block adds or removes the key block, they do not (svelte test key-block-transition-local)',
	kind: 'runtime',
	html: '<button>x</button><button>y</button><div></div>',

	test({ target, assert, flushSync, raf }) {
		const [x, y] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		x.click();
		flushSync();
		raf.tick(0);
		assert.equal(div.querySelector('p').dataset.t, undefined);

		y.click();
		flushSync();
		assert.equal(div.querySelectorAll('p').length, 2);
		const [leaving, incoming] = div.querySelectorAll('p');
		raf.tick(50);
		assert.equal(leaving.dataset.t, '0.5');
		assert.equal(incoming.dataset.t, '0.5');
		raf.tick(100);
		assert.htmlEqual(div.innerHTML, '<p data-t="1">2</p>');

		x.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '');
		x.click();
		flushSync();
		const p = div.querySelector('p');
		raf.tick(150);
		raf.tick(300);
		assert.equal(div.querySelector('p'), p);
		assert.equal(p.dataset.t, undefined);
	}
});
