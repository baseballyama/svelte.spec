<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c6', uid);
</script>

<img alt="" src={v.s} use:act={'u7'} {@attach att('u8')} /><button disabled={v.f} title={v.z}>t9-{v.b}</button>
