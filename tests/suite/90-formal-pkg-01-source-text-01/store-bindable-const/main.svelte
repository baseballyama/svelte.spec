<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const bindable = writable(0);
	const v = $bindable;
	$: y = x;
</script>

<p>text</p>
