import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.deps.sync', 'derived.lazy.expression'],
	description: "State read by a function declaration or an arrow function that the derived expression calls is a dependency (ported from runtime-runes/derived-indirect-fn, derived-indirect-arrow-fn, derived-indirect-fn-2)",
	kind: "runtime",
	html: "<button>0 0</button>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 3</button>');
	}
});
