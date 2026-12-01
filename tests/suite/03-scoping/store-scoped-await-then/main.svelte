<script>
	import { writable } from 'svelte/store';
</script>

{#await Promise.resolve(writable(1)) then s}
	<p>{$s}</p>
{/await}
