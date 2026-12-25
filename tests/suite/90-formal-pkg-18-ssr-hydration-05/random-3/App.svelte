<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
</script>

<C1 /><p id={v.a} use:act={'u29'} {@attach att('u30')}>t28-{v.a}</p><img alt="" src={v.same} use:act={'u31'} />
