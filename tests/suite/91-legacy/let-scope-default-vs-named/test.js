import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.default', 'legacy.let.named-slot'],
	description: 'A let: directive on the component element is in scope only in the default slot content; a named slot sees it only through its own let: directive, otherwise the binding of the parent of the same name (ported from runtime-legacy/component-slot-let-scope-3 and component-slot-let-scope)',
	kind: 'runtime',
	html: '<div><p>default: 0</p><p slot="foo">foo: 0</p><p slot="bar">bar: 42</p><span>undefined</span><button>+1</button></div>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<div><p>default: 1</p><p slot="foo">foo: 1</p><p slot="bar">bar: 42</p><span>undefined</span><button>+1</button></div>'
		);
	}
});
