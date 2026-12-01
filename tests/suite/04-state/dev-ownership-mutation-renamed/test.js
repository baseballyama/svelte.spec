import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation"],
	description: "Mutating an unbound prop that is renamed in the destructuring pattern warns like an unrenamed one (proposed expected failure of the reference implementation; development mode)",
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
