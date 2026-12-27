import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.precedence'],
	description: 'A prop bound with two functions wins over a spread property of the same name, whatever their order',
	kind: 'runtime',
	html: '<i>bound</i><i>bound</i>'
});
