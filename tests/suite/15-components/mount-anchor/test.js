import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.anchor'],
	description: 'mount with an anchor inserts the component content immediately before the anchor node (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div><span>a</span><span>b</span></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><span>a</span><p>mounted</p><span>b</span></div>');
	}
});
