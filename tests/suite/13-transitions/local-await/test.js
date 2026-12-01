import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local'],
	description: 'When an await block switches branches, the local outro of the old branch and the local intro of the new branch play, and the old branch stays until its outro ends',
	kind: 'runtime',
	ssrHtml: '<button>resolve</button><button>new</button><p>pending</p>',

	async test({ target, assert, flushSync, raf, logs }) {
		const [resolve, renew] = target.querySelectorAll('button');
		resolve.click();
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>resolve</button><button>new</button><p>done</p>');

		logs.length = 0;
		renew.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		assert.deepEqual([...logs].sort(), ['done both', 'pending both']);
		assert.htmlEqual(target.innerHTML, '<button>resolve</button><button>new</button><p>done</p><p>pending</p>');
		raf.tick(600);
		assert.htmlEqual(target.innerHTML, '<button>resolve</button><button>new</button><p>pending</p>');
	}
});
