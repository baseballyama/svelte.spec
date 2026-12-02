<script>
	import { writable } from 'svelte/store';
	const doubled = writable(0);
	let n = 1;
	$: $doubled = n * 2;
</script>

<button on:click={() => n++}>inc</button>
<p>{$doubled}</p>
