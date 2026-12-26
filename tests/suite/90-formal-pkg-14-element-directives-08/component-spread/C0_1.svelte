<svelte:options runes={true} />
<script>
	import C0_2 from './C0_2.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
</script>

<C0_2 {...props} {@attach build({fn: 'z'})} />
