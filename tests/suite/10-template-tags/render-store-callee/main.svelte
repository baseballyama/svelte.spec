<script>
	import { writable } from 'svelte/store';
	const snippet = writable(hello);
</script>

{#snippet hello()}<p>hello world</p>{/snippet}
{#snippet bye()}<p>bye</p>{/snippet}

<button onclick={() => snippet.set(bye)}>change</button>
{@render $snippet()}
