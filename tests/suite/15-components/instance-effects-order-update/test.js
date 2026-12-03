import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.effects-order', 'component.instance.order'],
	description: 'Effects of child instances run before those of their parent, siblings in document order, both after the instantiation and when the same state change re-runs them; pre effects run parent first (ported from runtime-runes/lifecycle-render-order-for-children, without the template evaluation order, which is implementation-defined)',
	kind: 'runtime',
	html: '<button>inc</button><ul><li>1</li><li>2</li><li>3</li></ul>',

	test({ target, assert, flushSync, logs }) {
		const expected = (n) => [
			`parent: pre ${n}`,
			`1: pre ${n}`,
			`2: pre ${n}`,
			`3: pre ${n}`,
			`1: effect ${n}`,
			`2: effect ${n}`,
			`3: effect ${n}`,
			`parent: effect ${n}`
		];
		assert.deepEqual(logs, expected(0));
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, expected(1));
	}
});
