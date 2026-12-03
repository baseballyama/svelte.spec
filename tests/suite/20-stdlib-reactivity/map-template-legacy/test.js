import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.values', 'lib.reactivity.set.iterate', 'lib.reactivity.date.getter', 'lib.reactivity.url.composite'],
	description: 'The template of a legacy-mode component follows SvelteMap, SvelteSet, SvelteDate and SvelteURL instances written by an event handler, although the instances are not reactive declarations',
	kind: 'runtime',
	html: '<p>a=1; 1 1 0 https://a.test/x</p><button>go</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		button.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'a=1;b=2; 2 1,2 2 https://a.test/y2');
		button.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'a=1;b=3; 2 1,2,3 3 https://a.test/y3');
	}
});
