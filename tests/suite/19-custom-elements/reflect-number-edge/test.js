import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.plain', 'ce.reflect.remove', 'ce.reflect.initial', 'ce.prop.set-no-conversion'],
	description: 'Reflected Number and untyped props are written with setAttribute (NaN, -0, objects become their String), and null or undefined removes the attribute; in runes mode undefined selects the fallback, which is reflected (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-number-edge');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('n'), '0');
		assert.equal(el.getAttribute('s'), 'x');
		el.n = NaN;
		flushSync();
		assert.equal(el.getAttribute('n'), 'NaN');
		el.n = -0;
		flushSync();
		assert.equal(el.getAttribute('n'), '0');
		el.n = null;
		el.s = { toString: () => 'obj' };
		flushSync();
		assert.equal(el.hasAttribute('n'), false);
		assert.equal(el.getAttribute('s'), 'obj');
		el.s = null;
		flushSync();
		assert.equal(el.hasAttribute('s'), false);
		el.s = undefined;
		flushSync();
		assert.equal(el.getAttribute('s'), 'x');
		el.remove();
	}
});
