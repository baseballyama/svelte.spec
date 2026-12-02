import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.this.destroy'],
	description: 'bind:this to a variable that is not state assigns the element that currently exists; a destroyed element does not null a variable that another element has taken over (from the Svelte test bind-this-no-state)',
	kind: 'runtime',
	html: '<button>1</button><button>2</button><button>3</button><p>...</p>',

	async test({ target, assert, tick }) {
		const [b1, b2, b3] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		for (const [button, expected] of [[b1, '1'], [b2, '2'], [b1, '1'], [b3, '3']]) {
			button.click();
			await tick();
			await tick();
			assert.equal(p.textContent, expected);
		}
	}
});
