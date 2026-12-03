<script>
	import { createRawSnippet } from 'svelte';
	let n = $state(1);
	let show = $state(false);
	const snippet = createRawSnippet((count) => ({
		render: () => '<b>x</b>',
		setup(el) {
			console.log('setup ' + el.previousElementSibling?.nodeName + ' ' + el.nextElementSibling?.nodeName);
			$effect(() => {
				console.log('effect ' + count());
			});
		}
	}));
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = !show)}>toggle</button>
{#if show}<div><i>a</i>{@render snippet(n)}<u>z</u></div>{/if}
