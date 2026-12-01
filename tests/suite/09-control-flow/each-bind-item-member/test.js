import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.bind-member'],
	description: 'Bindings to a member of the context, or to the collection through the index, write to the item',
	kind: 'runtime',
	html: '<input /><input /><input /><input /><output>a,b</output>',
	ssrHtml: '<input value="a" /><input value="a" /><input value="b" /><input value="b" /><output>a,b</output>',

	test({ target, assert, flushSync, window }) {
		const inputs = target.querySelectorAll('input');
		inputs[1].value = 'x';
		inputs[1].dispatchEvent(new window.Event('input'));
		flushSync();
		inputs[2].value = 'y';
		inputs[2].dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, 'x,y');
		assert.equal(inputs[0].value, 'x');
		assert.equal(inputs[3].value, 'y');
	}
});
