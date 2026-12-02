import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.async-first-value","store.sub.contract-function"],
	description: "If subscribe does not call the subscriber synchronously, the value is undefined until it does",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	html: "<button>emit</button><p>undefined</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>emit</button><p>later</p>');
	}
});
