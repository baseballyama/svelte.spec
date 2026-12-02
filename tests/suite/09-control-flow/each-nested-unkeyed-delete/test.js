import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.unkeyed.positional', 'each.unkeyed.shrink', 'each.item.reactive'],
	description: 'When the first element of an unkeyed each block is removed, every remaining position shows the next element, including its nested each block, and handlers refer to the new element (svelte test each-updates-3)',
	kind: 'runtime',
	html: '<ul><li><button>delete</button>a:a</li><li><button>delete</button>b:b</li><li><button>delete</button>c:c</li></ul>',

	test({ target, assert, flushSync }) {
		const [ul] = target.querySelectorAll('ul');
		ul.querySelector('button').click();
		flushSync();
		assert.htmlEqual(ul.innerHTML, '<li><button>delete</button>b:b</li><li><button>delete</button>c:c</li>');
		ul.querySelector('button').click();
		flushSync();
		assert.htmlEqual(ul.innerHTML, '<li><button>delete</button>c:c</li>');
	}
});
