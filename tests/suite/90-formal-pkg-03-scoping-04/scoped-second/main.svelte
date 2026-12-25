<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{$a}{#each [1] as a}{$a}{/each}
