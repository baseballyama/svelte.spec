import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates the template once, in document order: output already produced is not changed by later mutations',
	kind: 'ssr',
	html: '<p>0</p> <p>1</p>'
});
