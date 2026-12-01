<script>
	import { writable } from 'svelte/store';
	const store = writable({ x: 'a' });
</script>

<input bind:value={$store.x} />
