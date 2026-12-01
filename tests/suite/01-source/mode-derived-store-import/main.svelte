<script>
	import { derived } from 'svelte/store';
	export let a = 1;
	const d = $derived(a * 2);
</script>

<p>{d}</p>
