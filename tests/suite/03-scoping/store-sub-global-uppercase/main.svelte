<script module>
	import { writable } from 'svelte/store';
	globalThis.ScopingGlobalStore = writable('global');
</script>

<p>{$ScopingGlobalStore}</p>
