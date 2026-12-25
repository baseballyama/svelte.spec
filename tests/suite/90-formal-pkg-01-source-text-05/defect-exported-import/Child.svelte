<script module>
	import { item, log, show } from './log.js';
	item('Child.svelte', 'module', 0);
	import { value } from './lib.js';
</script>

<script>
	item('Child.svelte', 'instance', 0);
	import { value as other } from './lib.js';
	item('Child.svelte', 'instance', 1);
	export { value, other };
</script>

<p>{show('Child.svelte', 0, 0)}</p>
