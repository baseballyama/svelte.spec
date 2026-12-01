import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.await.once", "decl.await.derived"],
	description: "With experimental.async, a plain declarator with await is evaluated once and keeps its value, while $derived(await ...) is re-evaluated when its dependencies change",
	kind: "runtime",
	compileOptions: {"runes":true,"experimental":{"async":true}},
	ssrHtml: "<button>inc</button><p>2 3 1</p>",

	async test({ target, assert, tick, flushSync }) {
		for (let i = 0; i < 10 && !target.querySelector('p'); i++) await tick();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2 3 1</p>');
		target.querySelector('button').click();
		flushSync();
		for (let i = 0; i < 10; i++) await tick();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2 6 2</p>');
	}
});
