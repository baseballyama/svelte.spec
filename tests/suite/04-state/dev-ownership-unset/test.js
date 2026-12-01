import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation-bound"],
	description: "Mutating the $bindable fallback of a prop that the parent does not pass does not warn (the prop is unset; development mode)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>{}</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>{"x":{}}</button>');
	}
});
