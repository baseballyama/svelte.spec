import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.fromstore.reactive","lib.store.tostore.writable","lib.store.derived.single"],
	description: "fromStore and toStore inside a component, in every mode",
	kind: "runtime",
	html: "<button>inc</button><button>local</button><output>2 10</output>",

	test({ target, assert, flushSync }) {
		const [inc, loc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '4 10');
		loc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '4 11');
	}
});
