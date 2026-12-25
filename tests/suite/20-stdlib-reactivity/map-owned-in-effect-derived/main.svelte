<script>
	import { SvelteMap } from 'svelte/reactivity';

	$effect(() => {
		const map = new SvelteMap([['a', 1]]);
		const first = $derived(map.get('a'));
		console.log(first, map.get('a'));
		map.set('a', 5);
	});
</script>
