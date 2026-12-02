import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "Array patterns of a destructuring derived declarator: elisions are skipped, defaults apply to missing and undefined elements but not to null (boundary values)",
	kind: "runtime",
	html: "<button>fill</button><button>holes</button><output>dx dz dz</output>",
	test({ assert, target, flushSync }) {
		const [fill, holes] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		fill.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '1 3 3');
		holes.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'dx  null');
	}
});
