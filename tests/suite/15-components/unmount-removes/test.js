import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount', 'component.unmount.promise'],
	description: 'unmount destroys a mounted component synchronously: its nodes are removed from the target and its destroy callbacks run; it returns a promise (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>mount</button><button>unmount</button><div><span>keep</span></div><output></output>',

	test({ target, assert, flushSync, logs }) {
		const [mount, unmount] = target.querySelectorAll('button');
		mount.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<span>keep</span><p>child</p>');
		unmount.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<span>keep</span>');
		assert.deepEqual(logs, ['destroy', 'unmounted']);
		assert.htmlEqual(target.querySelector('output').innerHTML, 'true');
	}
});
