<script>
	import { writable } from 'svelte/store';
	import C from './C.svelte';
	const x = writable('store');
	const y = writable('store');
	let n = 1;
</script>

<button on:click={() => (n += 1)}>inc</button>
<C value={n} let:$x>
	<p>{$x}</p>
</C>
<C value={n} let:y={$y}>
	<p>{$y}</p>
</C>
