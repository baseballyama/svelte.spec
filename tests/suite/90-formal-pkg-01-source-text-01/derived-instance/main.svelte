<script>
	let x = 0, y;
	import { derived } from 'svelte/store';
	let d = $derived(1);
	$: y = x;
</script>

<p>text</p>
