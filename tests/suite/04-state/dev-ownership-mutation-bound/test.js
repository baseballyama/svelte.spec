import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation-bound"],
	description: "Mutating a bound prop, or a class instance with state fields, does not warn",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><button>0</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
	}
});
