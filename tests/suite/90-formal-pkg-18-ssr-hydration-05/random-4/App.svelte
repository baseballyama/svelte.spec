<script>
	import { script, act } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
</script>

<C1 /><button disabled={v.g} title={v.z} use:act={'u42'} use:act={'u43'}>t41-{v.a}</button>
