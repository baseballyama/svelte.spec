import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The name of an animate: directive is a reference resolved through template scopes: inside an outer each block whose context is named like an instance binding, it denotes the context. getBoundingClientRect is stubbed so that a reordered item moves. Server mode is omitted because animations do not run there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>reverse</button><ul><li>1</li><li>2</li></ul>',

	test({ target, assert, flushSync, logs, window }) {
		const proto = window.Element.prototype;
		const original = proto.getBoundingClientRect;
		proto.getBoundingClientRect = function () {
			const index = this.parentNode ? [...this.parentNode.children].indexOf(this) : 0;
			return { left: 0, top: index * 10, right: 10, bottom: index * 10 + 10, width: 10, height: 10, x: 0, y: index * 10 };
		};
		try {
			target.querySelector('button').click();
			flushSync();
		} finally {
			proto.getBoundingClientRect = original;
		}
		assert.htmlEqual(target.querySelector('ul').innerHTML, '<li>2</li><li>1</li>');
		assert.ok(logs.length > 0, 'the animation function was called');
		assert.ok(logs.every((l) => l === 'inner'), JSON.stringify(logs));
	}
});
