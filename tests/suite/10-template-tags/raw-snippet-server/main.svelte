<script>
	import { createRawSnippet } from 'svelte';
	let n = $state(1);
	let show = $state(true);
	const counter = createRawSnippet((count) => ({
		render: () => {
			console.log('render');
			return `
				<p>count: ${count()}</p>
			`;
		},
		setup: (element) => {
			console.log('setup ' + element.tagName.toLowerCase());
			$effect(() => {
				element.textContent = 'count: ' + count();
			});
			return () => console.log('teardown');
		}
	}));
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}{@render counter(n)}{/if}
