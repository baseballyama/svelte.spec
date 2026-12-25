<script>
	import { item, log, show } from './log.js';
	item('Reader.svelte', 'instance', 0);
	import { target } from './shared.svelte.js';
	item('Reader.svelte', 'instance', 1);
	const seen = $derived(target.of?.double + ':' + target.of?.tracked);
	item('Reader.svelte', 'instance', 2);
	$effect(() => void show('Reader.svelte', 7, target.of?.n + seen));
</script>

<p>{show('Reader.svelte', 0, target.of?.n)}</p>
<p>{show('Reader.svelte', 1, target.of?.double + '!')}</p>
<p>{show('Reader.svelte', 2, target.of?.big.v)}</p>
<p>{show('Reader.svelte', 3, target.of?.tracked)}</p>
<p>{show('Reader.svelte', 4, target.of?.constant.k)}</p>
<p>{show('Reader.svelte', 5, target.of?.add)}</p>
<p>{show('Reader.svelte', 6, seen)}</p>
