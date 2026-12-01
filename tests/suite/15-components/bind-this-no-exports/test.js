import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.exports-object'],
	description: 'The value bound by bind:this on a component without exports is an object, distinct for each instance',
	kind: 'runtime',
	ssrHtml: '<p>plain</p><p>plain</p><span>undefined false true</span>',
	html: '<p>plain</p><p>plain</p><span>object false false</span>'
});
