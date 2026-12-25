<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#each [1] as a (a)}<p {@attach $a}></p>{/each}
