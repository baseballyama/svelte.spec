<script>
	import { writable } from 'svelte/store';

	const state = writable((n) => n * 2);
	let x = $state(21);
</script>

<p>{x}</p>
