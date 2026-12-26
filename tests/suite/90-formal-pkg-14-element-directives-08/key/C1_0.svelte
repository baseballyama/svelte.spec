<svelte:options runes={false} />
<script>
	import { build, probe } from './lib.js';
	export let o = undefined;
</script>

<p {...o}></p>
