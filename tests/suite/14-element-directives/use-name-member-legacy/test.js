import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.member', 'use.call'],
	description: 'In legacy mode a dotted action name is called as a method of the object of the last property access',
	kind: 'runtime',
	ssrHtml: '<button>action</button>',
	html: '<button>bar1337</button>'
});
