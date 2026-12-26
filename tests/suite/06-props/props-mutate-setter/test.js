import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.plain'],
	description: 'Mutating a state field of a class instance passed as a prop calls its setter, which updates the readers of the field',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	html: '<button>0</button><p>0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1</p>');
	}
});
