import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning'],
	description: 'In development mode, mutating a renamed prop (`{ object: renamed }`) whose value is a state proxy owned by the parent warns: the prop is identified by its prop name, not by its local binding (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>0</button>',
	runtimeWarnings: ['ownership_invalid_mutation'],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
