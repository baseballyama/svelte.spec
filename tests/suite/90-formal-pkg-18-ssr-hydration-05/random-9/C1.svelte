<script>
	import { onMount } from 'svelte';
	import { script, ran, act } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	script('c3');
	onMount(() => ran('onMount', 'e4'));
	onMount(() => ran('onMount', 'e5'));
</script>

<C2 /><div>{@html v.k}</div>{#if v.g}<button disabled={v.g} title={v.z}>t10-{v.b}</button><input value={v.b} title={v.z} /><img alt="" src={v.same} /><button disabled={v.f} title={v.z} use:act={'u11'} use:act={'u12'}>{v.n}</button>{/if}
