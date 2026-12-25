<script module>
	import { item, log, show } from './log.js';
	item('Child.svelte', 'module', 0);
	import { value } from './lib.js';
	item('Child.svelte', 'module', 1);
	let shared = $state(1);
	item('Child.svelte', 'module', 2);
	const kept = $state({ v: 1 });
</script>

<script>
	item('Child.svelte', 'instance', 0);
	import { other } from './lib.js';
	item('Child.svelte', 'instance', 1);
	export { shared as 'shared state', shared as common, value, other as second, kept };
	item('Child.svelte', 'instance', 2);
	export function up() { shared += 1; }
</script>

<p>{show('Child.svelte', 0, shared)}</p>
<p>{show('Child.svelte', 1, kept.v)}</p>
