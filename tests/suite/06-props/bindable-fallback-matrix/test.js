import { defineTest } from '#harness';

const norm = (s) => s.replace(/\s+/g, ' ').trim();

export default defineTest({
	spec: ['props.fallback.undefined', 'props.fallback.reapply', 'bindable.bound.write', 'bindable.unbound.local', 'bindable.not-bindable', 'props.reassign.parent-wins'],
	description: 'Matrix of bound and unbound, defined and undefined props: fallbacks apply whenever the value is undefined, writes to bound bindable props (including undefined) reach the parent, writes to unbound ones are local until the parent changes (ported from runtime-runes/props-default-value-behavior)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const ps = () => [...target.querySelectorAll('p')].map((p) => norm(p.textContent));
		const [output] = target.querySelectorAll('output');
		const out = () => norm(output.textContent);
		const buttons = [...target.querySelectorAll('button')];
		const five = [0, 2, 4, 6].map((i) => buttons[i]);
		const undef = [1, 3, 5, 7].map((i) => buttons[i]);
		const [all10, allUndefined] = buttons.slice(8);

		assert.deepEqual(ps(), ['1', '0 0 0', '1', '0 0 0']);
		assert.equal(out(), '0 0 0 0 0');

		for (const b of undef) b.click();
		flushSync();
		assert.deepEqual(ps(), ['1', '0 0', '1', '0 0']);
		assert.equal(out(), '0 0 0 0');

		for (const b of five) b.click();
		flushSync();
		assert.deepEqual(ps(), ['1 5', '0 0 5', '1 5', '0 0 5']);
		assert.equal(out(), '0 0 0 5 0 5');

		all10.click();
		flushSync();
		assert.deepEqual(ps(), ['10 10 10', '10 10 10', '10 10 10', '10 10 10']);
		assert.equal(out(), '10 10 10 10 10 10 10 10 10 10');

		allUndefined.click();
		flushSync();
		assert.deepEqual(ps(), ['1', '1', '1', '1']);
		assert.equal(out(), '');
	},

	testServer({ assert, html }) {
		const ps = [...html.matchAll(/<p>([^<]*)<\/p>/g)].map((m) => norm(m[1]));
		assert.deepEqual(ps, ['1', '0 0 0', '1', '0 0 0']);
	}
});
