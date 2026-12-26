<svelte:options runes={true} />
<script>
	import C1_2 from './C1_2.svelte';
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
</script>

<C1_2 {...rest} {@attach build({fn: 'z'})} />
