import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.order"],
	description: "A bubble-phase listener added with on to an ancestor runs after the delegated onclick of a descendant",
	html: "<div><button>a</button><button>b</button></div><section><button>c</button></section>",
	kind: "runtime",
	test({ target, assert, logs }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		assert.deepEqual(logs, ['button', 'on div']);
	},
});
