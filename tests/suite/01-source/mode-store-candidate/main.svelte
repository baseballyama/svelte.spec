<script>
	import { writable } from 'svelte/store';
	export let a = 1;
	const state = writable(0);
</script>

<p>{a}{$state}</p>
