import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.decl.rename'],
	description: 'Boundary: a prop whose key is the empty string reads the property named "" of the props object, not a property named after its local binding',
	kind: 'runtime',
	html: '<p>[e]</p>'
});
