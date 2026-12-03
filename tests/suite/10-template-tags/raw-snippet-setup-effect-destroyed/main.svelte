<script>
	import { createRawSnippet } from 'svelte';
	let n = $state(1);
	let show = $state(true);
	const snippet = createRawSnippet((count) => ({
		render: () => '<b>x</b>',
		setup() {
			$effect(() => {
				console.log('effect ' + count());
			});
		}
	}));
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}{@render snippet(n)}{/if}
