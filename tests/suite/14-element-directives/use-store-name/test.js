import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'use.name.member', 'use.name.optional', 'use.server'],
	description: 'The first part of an action name may be a store subscription ($store.action); with ?. a nullish store value applies nothing; the server renders the content unchanged',
	kind: 'runtime',
	ssrHtml: '<button>update</button><div>server</div><p>server</p>',
	html: '<button>update</button><div>mounted</div><p>server</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><div>updated</div><p>server</p>');
	}
});
