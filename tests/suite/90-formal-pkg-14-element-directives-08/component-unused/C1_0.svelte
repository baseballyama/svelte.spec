<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let { o } = $props();
</script>

<p {...o} data-z={1}></p>
