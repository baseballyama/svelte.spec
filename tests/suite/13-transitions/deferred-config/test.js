import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.deferred', 'transition.fn.deferred-each-run', 'transition.fn.reuse'],
	description: 'A function returned by a transition function is called in a microtask with the run direction, once per run; reversal does not call the transition function again',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['fn both', 'deferred {"direction":"in"} true']);

		raf.tick(50);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.5');

		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['fn both', 'deferred {"direction":"in"} true', 'deferred {"direction":"out"} true']);

		raf.tick(75);
		assert.equal(p.style.opacity, '0.25');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
