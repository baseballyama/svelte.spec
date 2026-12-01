import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning', 'bindable.mutation'],
	description: 'Mutating a state proxy received through bind: does not warn',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><p>0</p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
