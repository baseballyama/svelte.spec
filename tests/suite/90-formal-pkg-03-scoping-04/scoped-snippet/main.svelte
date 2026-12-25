<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

{#snippet s(a)}{$a}{/snippet}
