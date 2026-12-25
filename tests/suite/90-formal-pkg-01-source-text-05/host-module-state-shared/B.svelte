<script module>
	import { item, log, show } from './log.js';
	item('B.svelte', 'module', 0);
	import * as all from './store.svelte.js';
</script>

<script>
	item('B.svelte', 'instance', 0);
	import { again } from './again.js';
	item('B.svelte', 'instance', 1);
	export function deep(v) { again.in.t = v; }
	item('B.svelte', 'instance', 2);
	export function whole(v) { all.store.in = v; }
</script>

<p>{show('B.svelte', 0, again.n + again.in.t)}</p>
<p>{show('B.svelte', 1, all.view.store.in.t)}</p>
<p>{show('B.svelte', 2, 0)}</p>
