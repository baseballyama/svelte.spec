import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The name of a shorthand bind: directive is a reference resolved through template scopes: inside the each block it binds the each item, not the instance binding of the same name (legacy mode, where each items are assignable)',
	kind: 'runtime',
	html: '<input><input><p>outer inner</p>',
	ssrHtml: '<input value="outer"><input value="inner"><p>outer inner</p>',

	test({ target, assert, flushSync, window }) {
		const [outer, inner] = target.querySelectorAll('input');
		assert.equal(outer.value, 'outer');
		assert.equal(inner.value, 'inner');
		inner.value = 'typed';
		inner.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'outer typed');
		outer.value = 'top';
		outer.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'top typed');
	}
});
