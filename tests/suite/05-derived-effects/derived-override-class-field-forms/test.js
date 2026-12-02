import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field.override"],
	description: "Public and private derived fields, declared in the class body or by constructor assignment, can be assigned before their first read; the assignment holds until a dependency changes (ported from runtime-runes/writable-derived-3)",
	kind: "runtime",
	html: "<button>inc</button><p>3 3 3 3</p>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>4 4 4 4</p>');
	}
});
