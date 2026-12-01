import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.update","markup.expression-tag.nullish"],
	description: "A text run updates its single text node when state changes",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <p>a 1 b x c</p>",
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const node = [...p.childNodes].find((n) => n.nodeType === 3);
		button.click();
		flushSync();
		assert.equal(p.textContent, 'a 2 b  c');
		assert.ok(node.isConnected);
		assert.equal(node.data, 'a 2 b  c');
	}
});
