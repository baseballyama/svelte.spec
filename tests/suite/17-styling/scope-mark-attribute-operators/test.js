import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute","css.scope.mark","css.analysis.attribute-case"],
	description: "Each attribute selector operator scopes exactly the elements whose attribute might match; an element whose static attribute cannot match does not bear the scope (ported from the reference tests css/omit-scoping-attribute-attribute-selector-*)",
	kind: 'runtime',
	props: { dynamic: 'bar' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
				const scoped = (/** @type {Element} */ el) => {
					el.classList.add('probe');
					const result = cs(el).outlineStyle === 'dotted';
					el.classList.remove('probe');
					return result;
				};
		const styled = ['a1', 'b1', 'c1', 'd1', 'e1', 'e2', 'f1', 'g1', 'h1'];
		for (const p of target.querySelectorAll('p')) {
			const s = styled.includes(p.textContent);
			assert.equal(cs(p).color === 'rgb(255, 0, 0)', s, p.textContent);
			assert.equal(scoped(p), s && p.textContent !== 'd2', p.textContent);
		}
		const [v1, v2] = target.querySelectorAll('video');
		assert.equal(cs(v1).color, 'rgb(255, 0, 0)');
		assert.equal(scoped(v2), false);
	}
});
