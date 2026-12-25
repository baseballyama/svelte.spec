<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const inspect = writable(0);
	const v = $inspect;
	$: y = x;
</script>

<p>text</p>
