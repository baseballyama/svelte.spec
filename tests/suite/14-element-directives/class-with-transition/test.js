import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));

export default defineTest({
	spec: ['class.truthy', 'class.update'],
	description: 'class: directives are applied to an element with an intro transition and keep applying while it plays and during its outro (client and hydrate: the element is created by an update)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button><button>border</button>',
	test({ target, assert, flushSync, raf }) {
		const [toggle, border] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(50);
		assert.deepEqual(classes(target, 'p'), ['border red']);
		border.click();
		flushSync();
		assert.deepEqual(classes(target, 'p'), ['red']);
		raf.tick(100);
		toggle.click();
		flushSync();
		raf.tick(150);
		assert.deepEqual(classes(target, 'p'), ['red']);
		raf.tick(250);
		assert.equal(target.querySelector('p'), null);
	}
});
