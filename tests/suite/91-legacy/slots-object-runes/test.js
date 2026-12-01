import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slots-object', 'legacy.slots-object.runes'],
	description: '$$slots may be read in runes mode; snippet props and the children content count as slots',
	kind: 'runtime',
	html: '<p>default,other</p>'
});
