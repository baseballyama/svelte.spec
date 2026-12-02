import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "Nested patterns, default values and rest elements of a destructuring derived declarator follow ECMAScript destructuring after every change; the derived function runs once per change however many variables are bound (ported from runtime-runes/derived-destructured)",
	kind: "runtime",
	html: "<button>change</button><button>empty</button><output>true 1 2 baz {} 1 [2,3]</output>",
	test({ assert, target, logs, flushSync }) {
		const [change, empty] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['compute']);
		change.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, ' 10 B z {"extra":1} 1 [2,3]');
		assert.deepEqual(logs, ['compute', 'compute']);
		empty.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, ' 10 B z {"extra":1}  []');
	}
});
