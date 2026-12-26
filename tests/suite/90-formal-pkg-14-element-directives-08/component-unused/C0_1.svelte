<svelte:options runes={true} />
<script>
	import C0_2 from './C0_2.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
</script>

<b></b>
<C0_2 {...props} />
