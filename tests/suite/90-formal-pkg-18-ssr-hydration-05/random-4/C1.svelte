<script>
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	script('c1');
	$effect(() => ran('effect', 'e2'));
</script>

<C2 /><div {...v.o} {@attach att('u39')} use:act={'u40'}><button disabled={v.f} title={v.z}>t20-{v.b}</button><span title={v.z} {...v.o} use:act={'u22'} use:act={'u23'}>t21-{v.a}</span><input value={v.n} title={v.z} use:act={'u24'} {@attach att('u25')} /><div lang={v.z} data-n={v.n} role="x"><div><p>t26-{v.b}</p><input value={v.a} title={v.z} use:act={'u27'} /></div><input value={v.n} title={v.z} {@attach att('u28')} {@attach att('u29')} /><img alt="" src={v.same} use:act={'u30'} {@attach att('u31')} /><div lang={v.z} data-n={v.n} role="x"><span id={v.a} use:act={'u33'}>t32-{v.a}</span><input type="checkbox" checked={v.f} {@attach att('u34')} /><input type="checkbox" checked={v.f} {@attach att('u35')} use:act={'u36'} /><button disabled={v.f} title={v.z} use:act={'u38'}>t37-{v.n}</button></div></div></div>
