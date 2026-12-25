<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const effect = writable(0);
	const v = $effect;
	$: y = x;
</script>

<p>text</p>
