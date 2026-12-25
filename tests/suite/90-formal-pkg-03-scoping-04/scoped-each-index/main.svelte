<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#each [1] as b, a ($a)}{b}{/each}
