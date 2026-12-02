import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.order', 'each.keyed.reuse'],
	description: 'When keyed items are reordered, the whole content of each item, including nested blocks, moves together (svelte test each-keyed-child-effect)',
	kind: 'runtime',
	html: '<button>reverse</button><div><p>1</p><p>(1)</p><i>1</i><p>2</p><p>(2)</p><i>2</i><p>3</p><p>(3)</p><i>3</i></div>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const asc = '<p>1</p><p>(1)</p><i>1</i><p>2</p><p>(2)</p><i>2</i><p>3</p><p>(3)</p><i>3</i>';
		const desc = '<p>3</p><p>(3)</p><i>3</i><p>2</p><p>(2)</p><i>2</i><p>1</p><p>(1)</p><i>1</i>';
		for (const html of [desc, asc, desc, asc]) {
			button.click();
			flushSync();
			assert.htmlEqual(div.innerHTML, html);
		}
	}
});
