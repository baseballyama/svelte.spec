import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.stop"],
	description: "When a delegated handler of a descendant stops propagation, a bubble-phase listener added with on to an ancestor is not called",
	html: "<div><button>a</button><button>b</button></div><section><button>c</button></section>",
	kind: "runtime",
	test({ target, assert, logs }) {
		const [, b] = target.querySelectorAll('button');
		b.click();
		assert.deepEqual(logs, ['button stop']);
	},
});
