import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local'],
	description: 'When the promise of an await block rejects, the local outro of the pending branch and the local intro of the catch branch play',
	kind: 'runtime',
	ssrHtml: '<button>reject</button><p class="pending"></p>',

	async test({ target, assert, flushSync, raf, logs }) {
		raf.tick(100);
		logs.length = 0;
		target.querySelector('button')?.click();
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		assert.deepEqual([...logs].sort(), ['catch both', 'pending both']);
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>reject</button><p class="catch"></p>');
	}
});
