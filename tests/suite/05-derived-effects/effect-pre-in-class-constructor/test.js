import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.class","effect.pre.init"],
	description: "A $effect.pre created by a class constructor during initialization runs synchronously in the constructor, then re-runs when the state field it reads changes (ported from runtime-runes/class-state-effect and class-state-extended-effect-derived)",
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
