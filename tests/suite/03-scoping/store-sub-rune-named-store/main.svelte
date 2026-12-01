<script>
	import { writable } from 'svelte/store';
	const state = writable('store value');
	const effect = writable('effect store');
</script>

<p>{$state} {$effect}</p>
