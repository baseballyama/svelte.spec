import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.error'],
	description: "In async mode, an exception thrown by the function of an outro is passed to the error boundary that encloses the block that removes the content (client and hydrate only: about an update)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	test({ target, flushSync, assert }) {
		const [button] = target.querySelectorAll('button');
		flushSync();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><i>outro failed</i>');
	}
});
