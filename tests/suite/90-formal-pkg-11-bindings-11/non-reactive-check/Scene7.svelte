<script>
	import { writable } from 'svelte/store';
	const s = writable({ a: 'x' });
</script>

<input bind:value={$s.a} />
