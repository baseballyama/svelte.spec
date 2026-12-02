<svelte:options runes={false} />

<script>
	import { writable } from 'svelte/store';

	const state = writable(Object.assign((n) => n * 2, { raw: (n) => n + 1 }));
	let x = $state(21);
	let y = $state.raw(1);
</script>

<p>{x} {y}</p>
