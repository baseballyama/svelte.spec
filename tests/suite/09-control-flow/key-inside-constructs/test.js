import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.initial', 'key.change'],
	description: 'Key blocks inside a snippet rendered twice, component children, svelte:element, svelte:boundary and an if block recreate their content when the key changes',
	kind: 'runtime',
	html: '<button>next</button><p><i>1</i><i>1</i></p><span><i>1</i></span><section><i>1</i></section><u>1</u><b>1</b>',

	test({ target, assert, flushSync }) {
		const before = [...target.querySelectorAll('i, u, b')];
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p><i>2</i><i>2</i></p><span><i>2</i></span><section><i>2</i></section><u>2</u><b>2</b>');
		const after = [...target.querySelectorAll('i, u, b')];
		assert.equal(after.length, before.length);
		for (let i = 0; i < after.length; i++) assert.notEqual(after[i], before[i]);
	}
});
