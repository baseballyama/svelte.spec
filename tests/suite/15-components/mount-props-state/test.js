import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.props'],
	description: 'Props passed to mount as a $state object are live: changing a property updates the mounted component (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><button>change</button><div></div>',

	test({ target, assert, flushSync }) {
		const [go, change] = target.querySelectorAll('button');
		go.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>one</p>');
		change.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>two</p>');
	}
});
