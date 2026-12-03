import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.iterate', 'lib.reactivity.set.size', 'lib.reactivity.set.has-absent', 'lib.reactivity.set.has-present'],
	description: 'A SvelteSet read by size, an each block and has() in a component follows add, delete and clear (ported from runtime-runes/reactive-set)',
	kind: 'runtime',
	html: '<button>delete initial</button><button>add</button><button>delete</button><button>clear</button><output><p>1</p><div>0</div></output>',

	test({ target, assert, flushSync }) {
		const [del_initial, add, del, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		del_initial.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0</p>');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1</p><div>1</div>');
		add.click();
		flushSync();
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>3</p><div>1</div><div>2</div><div>3</div><span>has 2</span>');
		del.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>2</p><div>1</div><div>2</div><span>has 2</span>');
		clear.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0</p>');
	}
});
