import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.no-proxy","derived.override"],
	description: "Mutating a plain object returned by a derived is not reactive; assigning the same object to the derived notifies nothing; assigning a copy is a change (ported from runtime-runes/writable-derived-4)",
	kind: "runtime",
	html: "<button>mutate</button><button>assign self</button><button>assign copy</button><div>1</div>",
	test({ assert, target, flushSync }) {
		const [mutate, self, copy] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		mutate.click();
		flushSync();
		assert.equal(div.textContent, '1');
		self.click();
		flushSync();
		assert.equal(div.textContent, '1');
		copy.click();
		flushSync();
		assert.equal(div.textContent, '2');
		mutate.click();
		flushSync();
		assert.equal(div.textContent, '2');
		copy.click();
		flushSync();
		assert.equal(div.textContent, '3');
	}
});
