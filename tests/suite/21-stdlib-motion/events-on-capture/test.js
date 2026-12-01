import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.capture"],
	description: "A capture listener added with on runs before the delegated handlers of the same dispatch",
	html: "<div><button>a</button><button>b</button></div><section><button>c</button></section>",
	kind: "runtime",
	test({ target, assert, logs }) {
		const [, , c] = target.querySelectorAll('button');
		c.click();
		assert.deepEqual(logs, ['on div capture', 'section button']);
	},
});
