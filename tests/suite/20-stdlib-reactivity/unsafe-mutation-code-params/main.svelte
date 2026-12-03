<script>
	import { SvelteURLSearchParams } from 'svelte/reactivity';

	const instance = new SvelteURLSearchParams('a=1');
	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		instance.append('b', '2');
		return 'written';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{value}</p>
