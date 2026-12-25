<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

<button on:click={(a) => $a}>x</button>
