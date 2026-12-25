<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const state = writable(0);
	const v = $state;
	$: y = x;
</script>

<p>text</p>
