import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general'],
	description: 'Bindings marked any are accepted on MathML elements and on custom elements',
	kind: 'compile',
	warnings: []
});
