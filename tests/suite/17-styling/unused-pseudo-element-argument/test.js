import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.warning', 'css.analysis.pseudo'],
	description: 'Selectors in the arguments of pseudo-element selectors are not analyzed: p::slotted(.unused) is not reported, although no element of the component has class unused',
	kind: 'compile',
	warnings: []
});
