import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.memo","derived.equality","derived.lazy","derived.read.current"],
	description: "With experimental.async, deriveds are lazy, memoized, notify only on change, and a read after a write returns the new value before any flush",
	kind: "runtime",
	modes: ["client","hydrate"],
	compileOptions: {"experimental":{"async":true}},
	html: "<button>2 2</button><button>read</button>",
	test({ assert, target, logs, flushSync }) {
		const [inc, read] = target.querySelectorAll('button');
		inc.click();
		read.click();
		flushSync();
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>6 6</button><button>read</button>');
		assert.deepEqual(logs, ['compute', ['e', 0], 'compute', ['read', 4], ['e', 1], 'compute']);
	}
});
