import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.const-order', 'const.value', 'const.reactive'],
	description:
		'A const tag in the content of svelte:boundary has the value of its initializer when it reads a $derived of a preceding declaration tag, and follows its changes',
	kind: 'runtime',
	html: '<button>inc</button><p>3</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>5</p>');
	}
});
