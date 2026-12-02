import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "A destructuring derived declarator whose expression is another derived variable (here a string, destructured by property) updates when that derived changes (ported from runtime-runes/derived-destructured-from-derived)",
	kind: "runtime",
	html: "<button>3</button>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>6</button>');
	}
});
