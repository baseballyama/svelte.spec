import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration', 'legacy.reactive.store'],
	description: 'Bindings implicitly declared by destructuring a store value are undefined when the value lacks them and update when the store changes (ported from runtime-legacy/reactive-values-store-destructured-undefined)',
	kind: 'runtime',
	html: '<p></p><p></p><button>set</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>a</p><p>b</p><button>set</button>');
	}
});
