import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.duplicate', 'attr.duplicate', 'bind.early.duplicate'],
	description: 'Several attributes and bind: directives named `this` on a component element are not a duplicate',
	kind: 'compile',
	compileOptions: { runes: true }
});
