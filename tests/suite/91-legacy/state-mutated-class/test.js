import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutated-class'],
	description: 'A component whose template references and mutates a class declaration is instantiated normally',
	kind: 'runtime',
	html: '<button>1</button>'
});
