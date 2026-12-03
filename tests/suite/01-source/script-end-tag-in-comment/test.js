import { defineTest } from '#harness';

export default defineTest({
spec: ['source.script.end-tag'],
	description: 'A </script> inside a JavaScript comment ends the script; what follows is template',
	kind: 'runtime',
	html: '<p>x</p>'
});
