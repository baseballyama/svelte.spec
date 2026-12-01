import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.reuse', 'each.keyed.order', 'each.keyed.index'],
	description: 'In a keyed each block, items keep their DOM nodes when the list is reordered; the DOM order follows the list and the index reflects the new position',
	kind: 'runtime',
	html: '<button>reverse</button><button>shuffle</button><output><span>0:a</span><span>1:b</span><span>2:c</span><span>3:d</span></output>',

	test({ target, assert, flushSync }) {
		const [reverse, shuffle] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const by_name = () => Object.fromEntries([...output.querySelectorAll('span')].map((s) => [s.textContent.split(':')[1], s]));
		const before = by_name();

		reverse.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>0:d</span><span>1:c</span><span>2:b</span><span>3:a</span>');
		assert.deepEqual(by_name(), before);

		shuffle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>0:b</span><span>1:d</span><span>2:a</span><span>3:c</span>');
		assert.deepEqual(by_name(), before);
	}
});
