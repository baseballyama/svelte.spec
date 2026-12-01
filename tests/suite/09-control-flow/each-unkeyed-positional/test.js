import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.unkeyed.positional', 'each.unkeyed.grow', 'each.unkeyed.shrink'],
	description: 'In an unkeyed each block the item at each position keeps its nodes and shows the new value; growing appends items and shrinking removes trailing items',
	kind: 'runtime',
	html: '<button>reverse</button><button>shift</button><button>push</button><output><span>0:a</span><span>1:b</span><span>2:c</span></output>',

	test({ target, assert, flushSync }) {
		const [reverse, shift, push] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [s0, s1, s2] = output.querySelectorAll('span');

		reverse.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>0:c</span><span>1:b</span><span>2:a</span>');
		assert.deepEqual([...output.querySelectorAll('span')], [s0, s1, s2]);

		shift.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>0:b</span><span>1:a</span>');
		assert.deepEqual([...output.querySelectorAll('span')], [s0, s1]);
		assert.equal(s2.isConnected, false);

		push.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>0:b</span><span>1:a</span><span>2:z</span>');
		const spans = [...output.querySelectorAll('span')];
		assert.equal(spans[0], s0);
		assert.equal(spans[1], s1);
		assert.notEqual(spans[2], s2);
	}
});
