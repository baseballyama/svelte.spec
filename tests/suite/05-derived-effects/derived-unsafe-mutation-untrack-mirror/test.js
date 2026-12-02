import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation.exceptions"],
	description: "A write performed inside untrack during the evaluation of a derived does not throw and takes effect (ported from runtime-runes/untrack-allows-writes)",
	kind: "runtime",
	html: "<button>0 0 0</button>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 1 2</button>');
	}
});
