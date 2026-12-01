<script module>
	import { writable } from 'svelte/store';
	const count = writable(0);
	const x = $state($count);
</script>

<p>{x}</p>
