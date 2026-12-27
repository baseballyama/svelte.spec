<script>
	import { writable } from 'svelte/store';
	const s = writable([{ a: 'x' }]);
</script>

{#each $s as item}
	<input bind:value={item.a} />
{/each}
