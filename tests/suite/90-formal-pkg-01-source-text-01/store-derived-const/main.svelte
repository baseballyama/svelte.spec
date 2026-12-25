<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const derived = writable(0);
	const v = $derived;
	$: y = x;
</script>

<p>text</p>
