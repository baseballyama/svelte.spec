import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.keyed.insert', 'each.unkeyed.grow'],
	description: 'Each blocks inside a snippet rendered twice, component children, svelte:element, svelte:boundary and a key block render and update',
	kind: 'runtime',
	html: '<button>add</button><p><i>1a</i><i>1b</i><i>2a</i><i>2b</i></p><span><i>a</i><i>b</i></span><section><i>a</i><i>b</i></section><u>a</u><u>b</u><b>a</b><b>b</b>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>add</button><p><i>1z</i><i>1a</i><i>1b</i><i>2z</i><i>2a</i><i>2b</i></p><span><i>z</i><i>a</i><i>b</i></span><section><i>z</i><i>a</i><i>b</i></section><u>z</u><u>a</u><u>b</u><b>z</b><b>a</b><b>b</b>'
		);
	}
});
