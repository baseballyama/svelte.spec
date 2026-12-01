import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-class'],
	description: 'A class declaration referenced in the collection expression of an each block whose item is mutated is not made legacy state; the component mounts normally (proposed expected failure: the reference reads the class as a source and throws)',
	kind: 'runtime',
	html: '<button>1</button>'
});
