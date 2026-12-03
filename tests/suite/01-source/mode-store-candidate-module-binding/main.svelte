<script module>
	import { writable } from 'svelte/store';
	const state = writable(0);
</script>

<script>
	export let a = 1;
</script>

<p>{a}{$state}</p>
