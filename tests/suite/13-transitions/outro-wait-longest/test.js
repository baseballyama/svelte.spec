import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.wait', 'transition.outro.global'],
	description: 'Removed content stays in the document until the last of its outros, including global outros in nested blocks, has finished',
	kind: 'runtime',
	html: '<button>toggle</button><p></p><div><span></span></div><i></i>',

	test({ target, assert, flushSync, raf }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p></p><div><span></span></div><i></i>');
		raf.tick(149);
		assert.ok(target.querySelector('span'));
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
