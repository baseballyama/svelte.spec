import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.annotations', 'ts.erase.declarations', 'ts.erase.expressions', 'ts.erase.imports', 'ts.lang-any-script'],
	description: 'TypeScript in the module script is erased, and its types are visible to the instance script',
	kind: 'runtime',
	html: '<p>n,false,hello,true,true,true goodbye</p>'
});
