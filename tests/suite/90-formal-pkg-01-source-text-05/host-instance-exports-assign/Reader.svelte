<script>
	import { item, log, show } from './log.js';
	item('Reader.svelte', 'instance', 0);
	import { target } from './shared.svelte.js';
</script>

<p>{show('Reader.svelte', 0, target.of?.state.in.y)}</p>
<p>{show('Reader.svelte', 1, target.of?.sum)}</p>
<p>{show('Reader.svelte', 2, target.of?.raw.x)}</p>
