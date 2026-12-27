<script>
	import { writable } from 'svelte/store';
	import Inner0 from './Inner0.svelte';
	const s = writable({ a: 'x' });
</script>

<Inner0 bind:o={$s} />
