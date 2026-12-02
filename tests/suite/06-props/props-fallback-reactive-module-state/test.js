import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.reactive'],
	description: 'A fallback in use that reads module-level state through a function call is updated when that state changes (ported from runtime-runes/props-default-value-reactivity)',
	kind: 'runtime',
	html: '<p>greeting: Hello</p><button>change</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>greeting: Hola</p><button>change</button>');
		// restore the module state, which is shared between the modes of this test
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>greeting: Hello</p><button>change</button>');
	}
});
