import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.switch'],
	description: 'When a dynamic component switches, the local outros of elements directly in the old instance play, while those inside a nested block do not (that content stays, unanimated, until the outro finishes)',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p><span>nested</span>',

	test({ target, assert, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		raf.tick(20);
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p style="opacity: 0.8;">A</p><span>nested</span><p>B</p>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p>');
	}
});
