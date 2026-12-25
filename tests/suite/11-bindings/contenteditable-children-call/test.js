import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.children-static'],
	description: 'An expression tag that contains a call, in the content of an element with a content binding, renders its value',
	kind: 'runtime',
	html: '<div contenteditable="true"><em>seed x</em></div>'
});
