import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning'],
	description: 'A mutation through a computed literal key of a state proxy prop warns in development mode (no server mode: the warning is emitted on interaction)',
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
