<script module>
	import { derived } from 'svelte/store';
	export const store = derived([], () => 1);
</script>

<script>
	let x = 0, y;
	let d = $derived(1);
	$: y = x;
</script>

<p>text</p>
