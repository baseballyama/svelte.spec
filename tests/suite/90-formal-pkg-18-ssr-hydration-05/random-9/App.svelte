<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	const uid = $props.id();
	script('root', uid);
	$effect(() => ran('effect', 'e1'));
	onMount(() => ran('onMount', 'e2'));
</script>

{#if v.f}<C1 /><C3 /><input value={v.a} title={v.z} /><p {...v.o} {@attach att('u23')}>t22-{v.b}</p>{:else}<button disabled={v.g} title={v.z}>t24-{v.b}</button><input type="checkbox" checked={v.g} />{/if}<input type="checkbox" checked={v.f} /><div lang={v.z} data-n={v.n} role="x" use:act={'u31'}><input type="checkbox" checked={v.g} use:act={'u25'} /><span lang={v.z} data-n={v.n} role="x">t26-{v.b}</span><p id={v.a} use:act={'u28'} use:act={'u29'}>t27-{v.a}</p><div {...v.o}><button disabled={v.g} title={v.z}>t30-{v.a}</button><img alt="" src={v.same} /><button disabled={v.g} title={v.z}>{v.b}</button></div></div>
