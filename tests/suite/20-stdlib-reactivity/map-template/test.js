import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.values', 'lib.reactivity.map.get-present', 'lib.reactivity.map.size'],
	description: 'A SvelteMap iterated by an each block in a component, with event handlers that read and write it: the block follows set, delete and clear (ported from runtime-runes/reactive-map)',
	kind: 'runtime',
	html: '<button>set if</button><button>set if 1</button><button>add</button><button>delete</button><button>clear</button><output><p>0:0</p></output>',

	test({ target, assert, flushSync }) {
		const [set_if, set_if_1, add, del, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		set_if.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0:1</p>');
		set_if_1.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0:0</p>');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0:0</p><p>2:2</p>');
		add.click();
		flushSync();
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0:0</p><p>2:2</p><p>3:3</p><p>4:4</p>');
		del.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>0:0</p><p>2:2</p><p>3:3</p>');
		clear.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '');
		add.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1:1</p>');
	}
});
