<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	// calls no subscriber
	const b = { subscribe: () => () => {} };
	let s = $state.raw(a);
</script>

<button onclick={() => (s = b)}>change</button>
<p>{String($s)}</p>
