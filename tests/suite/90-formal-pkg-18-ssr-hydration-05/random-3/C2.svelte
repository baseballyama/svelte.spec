<script>
	import { script, ran, att } from './run.js';
	import { v } from './values.svelte.js';
	import C3 from './C3.svelte';
	const uid = $props.id();
	script('c2', uid);
	$effect(() => ran('effect', 'e3'));
</script>

<C3 /><button disabled={v.g} title={v.z}>{v.a}</button><img alt="" src={v.same} {@attach att('u20')} /><button disabled={v.f} title={v.z} {@attach att('u22')}>t21-{v.n}</button>
