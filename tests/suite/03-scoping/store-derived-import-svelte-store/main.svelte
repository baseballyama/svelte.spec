<script>
	import { derived } from 'svelte/store';
	let a = $state(1);
	let x = $derived(a * 2);
	const d = derived([], () => 1);
</script>

<p>{x}{$d}</p>
