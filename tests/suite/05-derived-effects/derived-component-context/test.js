import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.component-context"],
	description: "The derived function runs with the component context in which the derived was created, so getContext works in it even when the derived is first evaluated in an event handler (ported from runtime-runes/derived-get-context)",
	kind: "runtime",
	html: "<button>10</button><button>read</button>",
	test({ assert, target, logs, flushSync }) {
		const [inc, read] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>20</button><button>read</button>');
		read.click();
		assert.deepEqual(logs, [20]);
	}
});
