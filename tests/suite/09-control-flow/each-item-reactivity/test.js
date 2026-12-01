import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.item.reactive'],
	description: 'The body reflects mutations of deeply reactive items and replacement of elements',
	kind: 'runtime',
	html: '<button>mutate</button><button>replace</button><button>mutate keyed</button><p><span>a</span><span>b</span></p><p><span>x</span></p>',

	test({ target, assert, flushSync }) {
		const [mutate, replace, mutate_keyed] = target.querySelectorAll('button');
		const [p1, p2] = target.querySelectorAll('p');
		mutate.click();
		flushSync();
		assert.htmlEqual(p1.innerHTML, '<span>a</span><span>B</span>');
		replace.click();
		flushSync();
		assert.htmlEqual(p1.innerHTML, '<span>A</span><span>B</span>');
		mutate_keyed.click();
		flushSync();
		assert.htmlEqual(p2.innerHTML, '<span>X</span>');
	}
});
