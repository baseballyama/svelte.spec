<script>
	let x = 0, y;
	import { readable as derived } from 'svelte/store';
	let d = $derived.by(() => 1);
	$: y = x;
</script>

<p>text</p>
