<script>
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c4', uid);
	$effect(() => ran('effect', 'e5'));
	$effect(() => ran('effect', 'e6'));
</script>

<input value={v.n} title={v.z} {@attach att('u7')} /><span id={v.a} use:act={'u9'} use:act={'u10'}>t8-{v.b}</span><p>t11-{v.a}</p><div {...v.o}><button disabled={v.f} title={v.z}>t12-{v.n}</button><p {...v.o}>{v.n}</p><img alt="" src={v.same} use:act={'u13'} /><div><img alt="" src={v.s} /><img alt="" src={v.s} {@attach att('u14')} {@attach att('u15')} /><p title={v.z} {...v.o} {@attach att('u17')}>t16-{v.b}</p><button disabled={v.f} title={v.z} use:act={'u19'}>t18-{v.a}</button></div></div>
