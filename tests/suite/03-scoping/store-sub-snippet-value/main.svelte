<script>
	import { writable } from 'svelte/store';
	let snippet = writable(hello);
</script>

{#snippet hello()}
	<p>hello world</p>
{/snippet}

{#snippet bye()}
	<p>bye</p>
{/snippet}

{@render $snippet()}
<button onclick={() => snippet.set(bye)}>x</button>
