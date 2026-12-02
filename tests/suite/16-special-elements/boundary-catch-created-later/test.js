import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render'],
	description: 'A boundary created by a block during a flush handles an exception thrown while its content is first created',
	kind: 'runtime',
	html: '<button>show</button>',
	test({ target, flushSync, assert }) {
		flushSync(() => target.querySelector('button').click());
		assert.htmlEqual(target.innerHTML, '<button>show</button><p>crash</p>');
	}
});
