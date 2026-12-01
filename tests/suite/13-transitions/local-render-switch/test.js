import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local.transparent', 'transition.outro.local'],
	description: 'When the snippet of a render tag changes, the local outro of the old content and the local intro of the new content play, and the old content stays until its outro ends',
	kind: 'runtime',
	html: '<button>switch</button><p>a</p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		// let the intro of the initial content (if any) finish
		raf.tick(150);
		logs.length = 0;
		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['a both', 'b both']);
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>switch</button><p>a</p><p>b</p>');
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>switch</button><p>b</p>');
	}
});
