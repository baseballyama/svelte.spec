<script>
	import { writable } from 'svelte/store';
	const count = writable(1);
	$: doubled = $count * 2;
</script>

<button on:click={() => count.update((n) => n + 1)}>x</button>
<p>{doubled}</p>
