<script>
	import { onMount } from 'svelte';
	import { script, ran } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
	onMount(() => ran('onMount', 'e1'));
</script>

<C1 /><span title={v.z} {...v.o}>t26-{v.n}</span><span>{v.b}</span><input value={v.n} title={v.z} />
