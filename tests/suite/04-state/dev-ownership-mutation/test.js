import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation"],
	description: "Mutating an unbound prop that holds a state proxy warns in development mode",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button>',
	runtimeWarnings: ['ownership_invalid_mutation'],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
