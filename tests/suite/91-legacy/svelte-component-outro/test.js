import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.switch'],
	description: 'When svelte:component switches, the outro transitions of the previous instance are played before its DOM is removed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>A</p><button>swap</button>',
	test({ target, assert, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent).sort(), ['A', 'B']);
		raf.tick(50);
		assert.equal(target.querySelectorAll('p').length, 2);
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<p>B</p><button>swap</button>');
	}
});
