import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.css-parse'],
	description: 'Each property: value declaration returned by css sets that CSS property; declarations after an empty one are ignored',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(50);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.marginLeft, '50px');
		assert.equal(p.style.backgroundColor, 'red');
		assert.equal(p.style.getPropertyValue('float'), 'left');
		assert.equal(p.style.opacity, '');
	}
});
