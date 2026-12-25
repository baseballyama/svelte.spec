<script>
	let x = 0, y;
	import { derived } from 'svelte/store';
	const store = derived([], () => 1);
	$: y = x;
</script>

{$store}
