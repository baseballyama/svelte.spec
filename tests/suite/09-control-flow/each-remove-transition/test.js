import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.remove-transition', 'each.keyed.remove'],
	description: 'A removed item stays in the DOM until its outro has finished',
	kind: 'runtime',
	html: '<button>remove b</button><button>clear</button><output><p>a</p><p>b</p><p>c</p></output>',

	test({ target, assert, flushSync, raf }) {
		const [remove, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const b = output.querySelectorAll('p')[1];

		remove.click();
		flushSync();
		raf.tick(50);
		assert.equal(b.isConnected, true);
		raf.tick(150);
		assert.equal(b.isConnected, false);
		assert.htmlEqual(output.innerHTML, '<p>a</p><p>c</p>');

		clear.click();
		flushSync();
		raf.tick(200);
		assert.equal(output.querySelectorAll('p').length, 2);
		raf.tick(300);
		assert.htmlEqual(output.innerHTML, '<i>empty</i>');
	}
});
