import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback', 'each.collection.nullish'],
	description: 'The else fragment stays in place and reacts to state while the collection changes between undefined, null and an empty array; it is removed for a non-empty list and created again afterwards (svelte test each-was-empty, sveltejs/svelte#13550)',
	kind: 'runtime',
	html: '<button>inc</button><button>undefined</button><button>null</button><button>empty</button><button>list</button><ul><li>count = <span>0</span></li></ul>',

	test({ target, assert, flushSync }) {
		const [inc, undef, nul, empty, list] = target.querySelectorAll('button');
		const [ul] = target.querySelectorAll('ul');
		const span = ul.querySelector('span');
		let n = 0;
		for (const b of [undef, nul, empty, undef]) {
			b.click();
			inc.click();
			flushSync();
			n++;
			assert.equal(ul.querySelector('span'), span);
			assert.equal(span.textContent, String(n));
		}

		list.click();
		flushSync();
		assert.htmlEqual(ul.innerHTML, '<li>1</li><li>2</li><li>3</li>');

		nul.click();
		inc.click();
		flushSync();
		assert.htmlEqual(ul.innerHTML, '<li>count = <span>5</span></li>');
		assert.notEqual(ul.querySelector('span'), span);
	}
});
