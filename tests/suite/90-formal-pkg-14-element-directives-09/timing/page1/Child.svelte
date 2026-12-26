<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n } = $props();
</script>

<em data-n={n}>{n}</em>
