<script>
	import { writable } from 'svelte/store';
	const count = writable('store');
</script>

{#snippet $count()}<b>snippet</b>{/snippet}
{@render $count()}
<p>{@render $count()} {typeof $count}</p>
