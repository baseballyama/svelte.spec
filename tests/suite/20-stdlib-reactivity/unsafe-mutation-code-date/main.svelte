<script>
	import { SvelteDate } from 'svelte/reactivity';

	const instance = new SvelteDate(0);
	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		instance.setTime(5);
		return 'written';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{value}</p>
