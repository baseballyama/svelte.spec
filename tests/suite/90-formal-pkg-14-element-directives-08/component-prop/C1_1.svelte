<svelte:options runes={true} />
<script>
	import C1_2 from './C1_2.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
	probe('b', () => props);
</script>

<b {...props}></b>
<C1_2 {...props} {@attach build({fn: 'k'})} />
