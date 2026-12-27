<script>
	import { writable } from 'svelte/store';
	import Inner1 from './Inner1.svelte';
	const s = writable({ a: 'x' });
</script>

<Inner1 o={$s} />
