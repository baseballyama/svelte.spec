import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.memo","derived.destructure","effect.teardown.rerun","effect.teardown.values"],
	description: "In development mode, deriveds are memoized, destructured deriveds update, and teardown functions see the previous values, as in production mode",
	kind: "runtime",
	modes: ["client","hydrate"],
	compileOptions: {"dev":true},
	html: "<button>2 2</button>",
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4 4</button>');
		assert.deepEqual(logs, ['compute', ['effect', 1], 'compute', ['teardown', 1], ['effect', 2]]);
	}
});
