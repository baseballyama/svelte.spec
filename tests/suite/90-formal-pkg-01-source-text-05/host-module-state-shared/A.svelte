<script>
	import { item, log, show } from './log.js';
	item('A.svelte', 'instance', 0);
	import { store } from './store.svelte.js';
	item('A.svelte', 'instance', 1);
	$effect(() => void show('A.svelte', 2, store.n));
	item('A.svelte', 'instance', 2);
	export function inc() { store.n += 1; }
</script>

<p>{show('A.svelte', 0, store.n)}</p>
<p>{show('A.svelte', 1, store.in.t)}</p>
