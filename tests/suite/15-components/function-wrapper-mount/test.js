import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.function.wrapper', 'context.mount-isolation'],
	description: 'mount accepts a wrapper function that sets context and calls a component; the context applies only to that mounted tree (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div><div></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><p>hi A</p></div><div><p> B</p></div>');
	}
});
