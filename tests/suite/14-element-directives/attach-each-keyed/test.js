import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.cleanup'],
	description: 'In a keyed each block, moving items neither cleans up nor re-runs their attachments; removing an item cleans up its attachment only',
	kind: 'runtime',
	html: '<button>reverse</button><button>remove</button><p>a</p><p>b</p>',
	test({ target, assert, logs, flushSync }) {
		const [reverse, remove] = target.querySelectorAll('button');
		reverse.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reverse</button><button>remove</button><p>b</p><p>a</p>');
		assert.deepEqual(logs, [['attach', 'a'], ['attach', 'b']]);
		remove.click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'a'], ['attach', 'b'], ['cleanup', 'a']]);
	}
});
