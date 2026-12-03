import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props'],
	description: '$$props spread onto a child passes every prop with its current value, and a later attribute overrides a spread property (ported from runtime-legacy/spread-own-props)',
	kind: 'runtime',
	html: '<div><p>foo: lol</p><p>baz: 42 (number)</p><p>qux: named</p></div><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p>foo: wut</p><p>baz: 43 (number)</p><p>qux: named</p></div><button>x</button>');
	}
});
