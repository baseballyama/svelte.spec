import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.owned-derived","effect.class"],
	description: "A $effect.pre created by a constructor called by a derived (read during initialization) is created and runs, and re-runs when the field it reads changes (ported from runtime-runes/class-state-effect-derived)",
	kind: "runtime",
	modes: ["client","hydrate"],
	html: "<button>10</button>",
	test({ assert, target, logs, flushSync }) {
		const btn = target.querySelector('button');
		btn.click();
		flushSync();
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>12</button>');
		assert.deepEqual(logs, [0, 10, 11, 12]);
	}
});
