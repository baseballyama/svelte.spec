<script>
	let x = 0, y;
	import { writable } from 'svelte/store';
	const props = writable(0);
	const v = $props;
	$: y = x;
</script>

<p>text</p>
