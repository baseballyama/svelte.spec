import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.untrack"],
	description: "A value read inside untrack by a derived does not re-evaluate it when written, but its current value is used when another dependency changes (ported from runtime-runes/untracked)",
	kind: "runtime",
	html: "<button>multiplier: 1</button><button>result: 0</button>",
	test({ assert, target, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>multiplier: 2</button><button>result: 2</button>');
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>multiplier: 3</button><button>result: 2</button>');
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>multiplier: 3</button><button>result: 6</button>');
	}
});
