import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'batch.flushsync.nested', 'reactivity.inv.no-lost-updates'],
	description: 'When a user effect calls flushSync() with a write that makes a block effect read another source, the block depends on that source afterwards: a later write to it re-runs the block (ported from the signals test "nested commit retains latest block dependencies"; client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p><button>trigger</button><button>b</button>',
	test({ target, assert, flushSync }) {
		const [trigger, b] = target.querySelectorAll('button');
		trigger.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
		b.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
