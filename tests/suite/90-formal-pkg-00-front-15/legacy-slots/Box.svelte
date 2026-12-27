<script>
	import { log } from './helpers.js';

	export let n = 9;
</script>

<header><slot up={log('up', n + 1)} name="top">no top {n}</slot></header><main><slot item={n}><i>fallback</i></slot></main>
