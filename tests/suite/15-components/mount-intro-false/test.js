import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.intro'],
	description: 'mount with intro: false does not play the intro transitions of the initial render (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	props: { intro: false },
	html: '<button>go</button><div></div>',

	test({ target, assert, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		raf.tick(50);
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>child</p>');
	}
});
