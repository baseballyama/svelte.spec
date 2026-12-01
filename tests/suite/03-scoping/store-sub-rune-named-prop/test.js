import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-name-declared"],
	description: "A prop named state that holds a store makes $state a store subscription",
	kind: 'runtime',
	html: "<p>from prop</p><button>x</button>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>changed</p><button>x</button>');
	}
});
