<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	script('c1');
</script>

<C2 /><button disabled={v.f} title={v.z} use:act={'u23'} {@attach att('u24')}>{v.b}</button><p id={v.a} {@attach att('u26')} use:act={'u27'}>t25-{v.b}</p>
