import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write"],
	description: "Teardown functions called in a flush see the values from before the writes that caused the re-run; a write made by a teardown function is seen by the teardown functions called after it and replaces the value written before the flush (ported from runtime-runes/effect-teardown-write)",
	kind: "runtime",
	modes: ["client","hydrate"],
	html: "<button>go</button><p>0</p>",
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [-1, -2]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>-2</p>');
	}
});
