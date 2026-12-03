<script>
	import { SvelteURL } from 'svelte/reactivity';

	const instance = new SvelteURL('https://example.com/p');
	let go = $state(false);
	const value = $derived.by(() => {
		if (!go) return 'idle';
		instance.pathname = '/q';
		return 'written';
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{value}</p>
