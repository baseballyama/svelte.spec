import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'reactivity.derived.pull', 'reactivity.inv.no-lost-updates'],
	description: 'A derived read by an effect and re-evaluated by a read outside any reaction before the flush (reading a new source) depends on the new source afterwards: a later write to it updates the effect (ported from the signals test "derived when connected should add new dependency to its reaction even when read outside effect"; client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p><button>switch</button><button>b</button>',
	test({ target, assert, flushSync, logs }) {
		const [switchToB, b] = target.querySelectorAll('button');
		switchToB.click();
		flushSync();
		assert.deepEqual(logs, ['read 0']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
		b.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
	}
});
