<script>
	import { fromStore, writable } from 'svelte/store';

	let loading = $state(false);
	const value = writable(0);
	const from = fromStore(value);
	const current = $derived(from.current);
</script>

<p>{loading ? 'loading' : $value}</p>
<p>{loading ? 'loading' : from.current}</p>
<p>{loading ? 'loading' : current}</p>
<button onclick={() => (loading = true)}>loading</button>
<button onclick={() => { $value++; loading = false; }}>increment</button>
