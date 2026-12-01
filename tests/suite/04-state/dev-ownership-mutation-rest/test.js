import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-rest"],
	description: "Mutating a state proxy reached through a rest prop does not emit ownership_invalid_mutation (development mode)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>0</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
