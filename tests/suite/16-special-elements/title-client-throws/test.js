import { defineTest } from '#harness';

const buttons = '<button>zero</button><button>one</button>';

export default defineTest({
	spec: ['svelte-head.title.client', 'svelte-boundary.catch.effect'],
	description:
		'A boundary handles an exception thrown by the expression of a title element, at first and in an update, and a reset sets the title; whether the title is then the old one or has the empty String for the value is implementation-defined (client only: server rendering throws)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, document, flushSync, assert }) {
		const click = (i) => {
			target.querySelectorAll('button')[i].click();
			flushSync();
		};
		assert.htmlEqual(target.innerHTML, `${buttons}<button>oops</button>`);
		assert.ok(['before', 'page !'].includes(document.title), document.title);
		click(1);
		click(2);
		assert.htmlEqual(target.innerHTML, `${buttons}<p>content</p>`);
		assert.equal(document.title, 'page 1!');
		click(0);
		assert.htmlEqual(target.innerHTML, `${buttons}<button>oops</button>`);
		assert.ok(['page 1!', 'page !'].includes(document.title), document.title);
	}
});
