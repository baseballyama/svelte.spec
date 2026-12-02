import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation-bound"],
	description: "A prop passed with a function binding is bound: mutating it in the child does not warn (port of runtime-runes/ownership-function-bindings; development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><p>0 0</p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button><p>1 0</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>1 1</p>');
	}
});
