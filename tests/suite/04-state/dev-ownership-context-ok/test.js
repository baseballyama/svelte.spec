import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation"],
	description: "Mutating a state proxy obtained from context, not from a prop, does not warn (port of runtime-runes/non-local-mutation-inherited-owner-1; development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>[]</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>[foo]</button>');
	}
});
