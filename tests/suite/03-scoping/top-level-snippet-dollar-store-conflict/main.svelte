<script>
	import { writable } from 'svelte/store';
	const count = writable(0);
	console.log($count);
</script>

{#snippet $count()}x{/snippet}
