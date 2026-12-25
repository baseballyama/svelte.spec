<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
	$effect(() => ran('effect', 'e1'));
	onMount(() => ran('onMount', 'e2'));
</script>

<C1 /><div use:act={'u30'}><input type="checkbox" checked={v.g} {@attach att('u20')} /><div lang={v.z} data-n={v.n} role="x" use:act={'u24'} use:act={'u25'}><img alt="" src={v.same} /><p id={v.a} {@attach att('u22')} {@attach att('u23')}>t21-{v.a}</p></div><p lang={v.z} data-n={v.n} role="x" {@attach att('u26')}>{v.n}</p><div {...v.o}><span lang={v.z} data-n={v.n} role="x">t27-{v.n}</span><button disabled={v.f} title={v.z} use:act={'u29'}>t28-{v.n}</button></div></div><p {...v.o} use:act={'u32'}>t31-{v.a}</p><img alt="" src={v.same} {@attach att('u33')} {@attach att('u34')} />
