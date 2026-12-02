import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.compound', 'store.sub.script-read', 'store.sub.assign'],
	description: 'Compound assignments and assignments at the top level of the instance script read and set the store synchronously',
	kind: 'runtime',
	html: '<p>3 bar</p>'
});
