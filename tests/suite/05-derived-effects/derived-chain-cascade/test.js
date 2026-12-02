import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.consistency","derived.equality"],
	description: "A derived that reads an unchanged intermediate derived before a changed one is still re-evaluated with the new value (ported from runtime-runes/derived-cascade)",
	kind: "runtime",
	html: "<button>00</button>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>01</button>');
	}
});
