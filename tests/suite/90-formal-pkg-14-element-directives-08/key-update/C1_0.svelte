<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let { o } = $props();
</script>

<p {...o}></p>
<b {...o}></b>
