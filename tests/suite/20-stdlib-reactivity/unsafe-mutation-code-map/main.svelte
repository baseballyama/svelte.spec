<script>
	import { SvelteMap } from 'svelte/reactivity';

	const instance = new SvelteMap([['a', 1]]);
	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		instance.set('a', 2);
		return 'written';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{value}</p>
