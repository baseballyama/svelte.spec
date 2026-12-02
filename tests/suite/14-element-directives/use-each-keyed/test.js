import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.destroy', 'use.order.tree'],
	description: 'In a keyed each block, each item element gets its own action; moving items does not call the action again, a new item calls it, and a removed item calls destroy',
	kind: 'runtime',
	html: '<button>reverse</button><button>add</button><button>remove</button><p>a</p><p>b</p>',
	test({ target, assert, logs, flushSync }) {
		const [reverse, add, remove] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['called', 'a'], ['called', 'b']]);
		reverse.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reverse</button><button>add</button><button>remove</button><p>b</p><p>a</p>');
		assert.deepEqual(logs, [['called', 'a'], ['called', 'b']]);
		add.click();
		flushSync();
		assert.deepEqual(logs.slice(2), [['called', 'c']]);
		remove.click();
		flushSync();
		assert.deepEqual(logs.slice(3).sort(), [['destroy', 'a'], ['destroy', 'b']]);
	}
});
