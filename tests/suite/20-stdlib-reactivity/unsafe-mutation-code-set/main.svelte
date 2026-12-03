<script>
	import { SvelteSet } from 'svelte/reactivity';

	const instance = new SvelteSet([1]);
	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		instance.add(2);
		return 'written';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{value}</p>
