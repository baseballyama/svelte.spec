import { defineTest } from '#harness';

export default defineTest({
spec: ['source.export.snippet', 'source.interface.named-exports'],
	description: 'A snippet exported from the module script can be imported and rendered by another component',
	kind: 'runtime',
	html: '<p>hello world</p>'
});
