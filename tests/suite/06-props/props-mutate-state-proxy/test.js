import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.proxy', 'props.mutate.warning'],
	description: 'Mutating a state proxy received as an unbound prop updates the parent and warns in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><p>0</p>',
	runtimeWarnings: ['ownership_invalid_mutation'],

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
