import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.scope.closure"],
	description: "A snippet body sees the current values of instance state, each contexts and const tags of enclosing fragments",
	kind: "runtime",
	html: "<button>change</button><p>#1:2</p><p>#2:4</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>*10:20</p><p>*2:4</p>');
	}
});
