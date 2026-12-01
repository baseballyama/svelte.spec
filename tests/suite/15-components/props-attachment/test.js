import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.component.spread'],
	description: 'An attachment on a component element is passed as a prop; spreading the props onto an element attaches it to that element',
	kind: 'runtime',
	ssrHtml: '<p>child</p>',
	html: '<p data-attached="yes">child</p>'
});
