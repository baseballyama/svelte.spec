import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.keyed.reuse', 'each.keyed.insert', 'each.keyed.order', 'each.server'],
	description: 'With experimental.async enabled, each blocks render and update as without it, including a collection expression that contains an await expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>unshift</button><p><span>0a</span><span>1b</span></p><p><i>a</i><i>b</i></p>',

	async test({ target, assert, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		const [keyed, awaited] = target.querySelectorAll('p');
		assert.htmlEqual(keyed.innerHTML, '<span>0a</span><span>1b</span>');
		assert.htmlEqual(awaited.innerHTML, '<i>a</i><i>b</i>');
		const [a] = keyed.children;

		button.click();
		await tick();
		assert.htmlEqual(keyed.innerHTML, '<span>0z</span><span>1a</span><span>2b</span>');
		assert.equal(keyed.children[1], a);
		assert.htmlEqual(awaited.innerHTML, '<i>z</i><i>a</i><i>b</i>');
	}
});
