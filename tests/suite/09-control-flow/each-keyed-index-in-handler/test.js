import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.index'],
	description: 'Event handlers inside a keyed each block see the current index of their item after a reorder (svelte test each-block-keyed-index-in-event-handler)',
	kind: 'runtime',
	html: '<button>reverse</button><p><button>a</button><button>b</button><button>c</button></p>',

	test({ target, assert, flushSync, logs }) {
		const [reverse, a, b, c] = target.querySelectorAll('button');
		reverse.click();
		flushSync();
		a.click();
		b.click();
		c.click();
		assert.deepEqual(logs, ['a2', 'b1', 'c0']);
	}
});
