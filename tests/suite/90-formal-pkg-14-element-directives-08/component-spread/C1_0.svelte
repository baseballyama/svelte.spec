<svelte:options runes={true} />
<script>
	import C1_1 from './C1_1.svelte';
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('p', () => rest);
	probe('b', () => rest);
	probe('b', () => rest);
</script>

<p data-own={1} {...rest}></p>
<b {...rest} {...rest}></b>
<C1_1 {...rest} />
