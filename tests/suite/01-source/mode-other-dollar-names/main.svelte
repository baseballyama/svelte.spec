<script>
	import { writable } from 'svelte/store';
	export let a = 1;
	const count = writable(0);
</script>

<p>{a}{$count}</p>
