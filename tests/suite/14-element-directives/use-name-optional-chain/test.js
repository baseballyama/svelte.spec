import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.optional', 'use.name.member'],
	description: 'Optional property accesses may follow other parts of an action name (a.b?.c, a?.b?.c); a nullish object before ?. applies nothing; the first part may be a prop',
	kind: 'runtime',
	ssrHtml: '<div></div><div></div><div></div><div></div><div></div>',
	html: '<div>state</div><div></div><div></div><div>prop</div><div></div>'
});
