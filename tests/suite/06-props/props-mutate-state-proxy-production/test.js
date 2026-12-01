import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.proxy', 'props.mutate.warning'],
	description: 'In production mode, mutating a state proxy received as an unbound prop updates the parent without a warning',
	kind: 'runtime',
	html: '<button>0</button><p>0</p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
