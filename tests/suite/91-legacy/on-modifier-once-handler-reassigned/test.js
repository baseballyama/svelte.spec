import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.once', 'legacy.on.handler-dynamic'],
	description: 'once limits the listener to one call even when the handler expression changes afterwards; a handler reassigned before the first event is the one called (ported from runtime-legacy/event-handler-dynamic-modifier-once)',
	kind: 'runtime',
	html: '<button>a</button><button>swap f</button><button>b</button><button>swap g</button><p>0</p>',
	test({ target, assert, flushSync }) {
		const [a, swapF, b, swapG] = target.querySelectorAll('button');
		a.click();
		flushSync();
		swapF.click();
		flushSync();
		a.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');
		swapG.click();
		flushSync();
		b.click();
		b.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '11');
	}
});
