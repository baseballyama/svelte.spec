import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.props'],
	description: 'mount without a props option passes an empty props object: prop defaults apply (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><p>0 default</p></div>');
	}
});
