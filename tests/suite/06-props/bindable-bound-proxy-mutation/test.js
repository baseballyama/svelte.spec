import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.proxy', 'bindable.mutation'],
	description: 'Mutating a state proxy received through a bound prop updates the child and the parent, and emits no ownership warning in development mode (ported from runtime-runes/proxy-prop-bound)',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	html: '<button>clicks: 0</button><p>object.count: 0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button><p>object.count: 1</p>');
	}
});
