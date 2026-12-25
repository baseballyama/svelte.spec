<script>
	import { item, log, show } from './log.js';
	item('Plain.svelte', 'instance', 0);
	export const only = 1;
</script>

<p>{show('Plain.svelte', 0, only)}</p>
