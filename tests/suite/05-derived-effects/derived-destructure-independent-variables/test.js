import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure","derived.equality"],
	description: "Each variable of a destructuring derived declarator is a separate derived: an effect that reads one variable re-runs only when that variable changes (ported from runtime-runes/derived-destructure)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [b1, b2, b3] = target.querySelectorAll('button');
		logs.length = 0;
		b1.click();
		flushSync();
		assert.deepEqual(logs, [['a', 1]]);
		logs.length = 0;
		b2.click();
		flushSync();
		assert.deepEqual(logs, [['b', 1]]);
		logs.length = 0;
		b3.click();
		flushSync();
		assert.deepEqual(logs, [['c', 1]]);
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><button>1</button>');
	}
});
