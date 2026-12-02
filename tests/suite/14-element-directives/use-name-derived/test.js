import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'use.name.member', 'use.name.computed'],
	description: 'The first part of an action name may refer to a $derived binding; its value is used as the object of the following property accesses',
	kind: 'runtime',
	ssrHtml: '<div></div><div></div>',
	html: '<div>applied </div><div>applied 1</div>'
});
