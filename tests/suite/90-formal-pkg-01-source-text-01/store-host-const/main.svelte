<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const host = writable(0);
	const v = $host;
	$: y = x;
</script>

<p>text</p>
