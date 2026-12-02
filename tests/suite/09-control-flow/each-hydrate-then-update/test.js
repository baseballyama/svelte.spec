import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.reuse', 'each.keyed.insert', 'each.keyed.remove', 'each.unkeyed.positional', 'each.server'],
	description: 'After hydration, each blocks update from their hydrated content: the node of a kept keyed item is the one that was present before the update',
	kind: 'runtime',
	html: '<button>update</button><p><i>a</i><i>b</i></p><p><i>a</i><i>b</i></p>',

	test({ target, assert, flushSync }) {
		const [keyed, unkeyed] = target.querySelectorAll('p');
		const b = keyed.children[1];
		const first = unkeyed.children[0];
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(keyed.innerHTML, '<i>b</i><i>c</i>');
		assert.equal(keyed.children[0], b);
		assert.htmlEqual(unkeyed.innerHTML, '<i>b</i><i>c</i>');
		assert.equal(unkeyed.children[0], first);
	}
});
