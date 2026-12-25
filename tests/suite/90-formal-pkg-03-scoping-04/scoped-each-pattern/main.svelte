<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#each [{}] as { a }}{#if true}<p title={$a}></p>{/if}{/each}
