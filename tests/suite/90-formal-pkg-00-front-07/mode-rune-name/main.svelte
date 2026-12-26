<script>
	import { writable } from 'svelte/store';
	const state = writable(0);
	export let n = 1;
</script>

<p>{n}{$state}</p>
