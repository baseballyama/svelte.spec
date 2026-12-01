<script>
	import { writable } from 'svelte/store';
	const count = writable(0);
</script>

{#snippet $count()}x{/snippet}
{@render $count()}
