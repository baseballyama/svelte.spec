import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.switch'],
	description: 'When a dynamic component switches, the new instance is created at once and the old instance stays in the DOM until its global outro transitions finish',
	kind: 'runtime',
	ssrHtml: '<button>swap</button><p>A</p>',

	test({ target, assert, flushSync, raf }) {
		// the intro of the initial mount (client mode) finishes first
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>A</p>');
		target.querySelector('button').click();
		flushSync();
		const ps = [...target.querySelectorAll('p')].map((p) => p.textContent);
		assert.deepEqual(ps, ['A', 'B']);

		raf.tick(400);
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p>');
	}
});
