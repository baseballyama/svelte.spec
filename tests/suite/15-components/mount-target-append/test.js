import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.target', 'component.mount.props'],
	description: 'mount without an anchor appends the component content at the end of the target, keeping existing content; props are optional (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div><span>existing</span></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><span>existing</span><p>default</p><p>second</p></div>');
	}
});
