import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.set'],
	description: 'A component with a spread attribute and a prop binding receives both, and the bound prop stays two-way (from the Svelte test bind-and-spread)',
	kind: 'runtime',
	html: '<button class="foo">0</button><button class="foo">0</button>',

	test({ target, assert, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button class="foo">1</button><button class="foo">1</button>');
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button class="foo">2</button><button class="foo">2</button>');
	}
});
