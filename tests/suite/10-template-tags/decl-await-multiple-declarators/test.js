import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.await.once', 'decl.destructuring'],
	description: 'With experimental.async, every declarator of a declaration tag with several declarators is initialized when an initializer awaits, on the client and on the server, and the bindings keep their values',
	kind: 'runtime',
	compileOptions: { runes: true, experimental: { async: true } },
	ssrHtml: '<button>inc</button><p>1 11 ab 1</p>',

	async test({ target, assert, tick, flushSync }) {
		for (let i = 0; i < 10 && !target.querySelector('p'); i++) await tick();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1 11 ab 1</p>');
		target.querySelector('button').click();
		flushSync();
		for (let i = 0; i < 10; i++) await tick();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1 11 ab 2</p>');
	}
});
