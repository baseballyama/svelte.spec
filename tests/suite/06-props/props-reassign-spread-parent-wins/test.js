import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local', 'props.reassign.parent-wins', 'props.reassign.fallback', 'bindable.unbound.local'],
	description: 'A value assigned during initialization is kept until the signals read by the getter change: with a spread that is replaced, the prop goes back to the (non-simple) fallback or to the new value; a prop the props object does not have keeps the local value (adapted from runtime-runes/props-default-value-rest)',
	kind: 'runtime',
	html: '<button>color</button><button>options</button><p>bar</p><p>bar</p>',
	ssrHtml: '<button>color</button><button>options</button><p>bar</p><p>bar</p>',

	test({ target, assert, flushSync }) {
		const [color, options] = target.querySelectorAll('button');
		const text = () => [...target.querySelectorAll('p')].map((p) => p.textContent).join(' ');
		color.click();
		flushSync();
		assert.equal(text(), 'foo bar');
		options.click();
		flushSync();
		assert.equal(text(), 'baz bar');
		color.click();
		flushSync();
		assert.equal(text(), 'foo bar');
	}
});
