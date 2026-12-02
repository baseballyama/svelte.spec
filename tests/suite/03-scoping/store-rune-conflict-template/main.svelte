<script>
	import { writable } from 'svelte/store';
	const state = writable(() => 'called');
</script>

<p>{$state()}</p>
