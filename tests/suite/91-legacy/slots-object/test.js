import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slots-object'],
	description: '$$slots has a truthy property for each slot for which the parent passed content',
	kind: 'runtime',
	html: '<p></p><p>default,footer</p><footer><b slot="footer">f</b></footer><p>named</p>'
});
