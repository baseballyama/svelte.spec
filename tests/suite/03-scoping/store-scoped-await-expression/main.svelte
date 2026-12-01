<script>
	import { writable } from 'svelte/store';
	const p = writable(Promise.resolve(1));
</script>

{#await $p then p}
	<p>{p}</p>
{/await}
