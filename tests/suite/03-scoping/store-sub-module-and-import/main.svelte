<script module>
	import { writable } from 'svelte/store';
	const moduleStore = writable('module');
</script>

<script>
	import { imported } from './stores.js';
	const fromScript = $moduleStore + '/' + $imported;
</script>

<p>{$moduleStore} {$imported} {fromScript}</p>
