import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant', 'legacy.let.default'],
	description: 'Near miss: bind: to a member expression rooted at parent state that uses a let: binding only as a computed key is not an assignment to the let: binding; it compiles without constant_binding and writes the parent array (ported from runtime-legacy/component-slot-let-in-binding)',
	kind: 'runtime',
	ssrHtml: '<div><label>1: <input value="a"></label><label>2: <input value="b"></label><label>3: <input value="c"></label></div><output>a,b,c</output>',
	test({ target, assert, flushSync, window }) {
		// The inputs are kept out of the compared HTML: when the server-rendered value attribute is removed after hydration is implementation-defined (bind.hydrate.remove-defaults).
		const [output] = target.querySelectorAll('output');
		const inputs = target.querySelectorAll('input');
		assert.deepEqual([...inputs].map((i) => i.value), ['a', 'b', 'c']);
		assert.deepEqual([...target.querySelectorAll('label')].map((l) => l.textContent.trim()), ['1:', '2:', '3:']);
		assert.htmlEqual(output.innerHTML, 'a,b,c');
		inputs[2].value = 'd';
		inputs[2].dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(output.innerHTML, 'a,b,d');
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.value), ['a', 'b', 'd']);
	}
});
