<svelte:options runes={false} />
<script>
	import C2_1 from './C2_1.svelte';
	import { build, probe } from './lib.js';
	probe('p', () => $$props);
	probe('b', () => $$props);
	probe('b', () => $$props);
</script>

<p data-own={1} {...$$props}></p>
<b {...$$props} {...$$props}></b>
<C2_1 {...$$props} />
