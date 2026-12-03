import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.named-exports'],
	description: 'A named export of the component module is the binding of the module script, even when the instance script declares a binding with the same name',
	kind: 'runtime',
	html: '<p>(42)</p>'
});
