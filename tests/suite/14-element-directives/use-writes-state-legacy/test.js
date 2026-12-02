import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.timing'],
	description: 'In legacy mode a state change made by an action when it is called on mount updates the template, as does a later change made by a listener it registered',
	kind: 'runtime',
	ssrHtml: '<button>0</button>',
	html: '<button>1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
