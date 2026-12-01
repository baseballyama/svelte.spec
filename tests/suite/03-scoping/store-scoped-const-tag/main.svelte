<script>
	import { writable } from 'svelte/store';
</script>

{#if true}
	{@const s = writable(1)}
	<p>{$s}</p>
{/if}
