import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.reuse', 'each.keyed.insert', 'each.keyed.remove', 'each.keyed.order'],
	description: 'New keys create new items at their position, missing keys are removed, and surviving items keep their nodes',
	kind: 'runtime',
	html: '<button>insert</button><button>remove first</button><button>mixed</button><output><span>a</span><span>b</span><span>c</span></output>',

	test({ target, assert, flushSync }) {
		const [insert, remove, mixed] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [a, b, c] = output.querySelectorAll('span');

		insert.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>a</span><span>x</span><span>b</span><span>c</span>');
		const x = output.querySelectorAll('span')[1];
		assert.deepEqual([...output.querySelectorAll('span')], [a, x, b, c]);

		remove.click();
		flushSync();
		assert.deepEqual([...output.querySelectorAll('span')], [x, b, c]);
		assert.equal(a.isConnected, false);

		mixed.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>y</span><span>x</span><span>c</span><span>z</span>');
		const spans = [...output.querySelectorAll('span')];
		assert.equal(spans[1], x);
		assert.equal(spans[2], c);
		assert.equal(b.isConnected, false);
	}
});
