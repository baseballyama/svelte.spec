<script module>
	import { item, log, show } from './log.js';
	item('C.svelte', 'module', 0);
	export * from './x.svelte.js';
	item('C.svelte', 'module', 1);
	export * from './y.js';
	item('C.svelte', 'module', 2);
	export { shared } from './y.js';
</script>

<script>

</script>

<p>{show('C.svelte', 0, 1)}</p>
