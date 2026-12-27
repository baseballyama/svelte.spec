<script>
	import { createRawSnippet } from 'svelte';

	let xs = $state([1]);

	const raw = createRawSnippet((x) => ({
		render: () => `<i>${x()}</i>`,
		setup(el) {
			console.log(`${x()} ${el.nextSibling !== null}`);
		}
	}));
</script>

<p>{#each xs as x}{@render raw(x)}{/each}</p>
<button onclick={() => (xs = [1, 2])}>add</button>
