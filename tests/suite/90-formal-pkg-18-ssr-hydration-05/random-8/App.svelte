<script>
	import { onMount } from 'svelte';
	import { script, ran } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('root', uid);
	onMount(() => ran('onMount', 'e1'));
	onMount(() => ran('onMount', 'e2'));
</script>

<input type="checkbox" checked={v.g} /><input type="checkbox" checked={v.f} /><span id={v.a}>t3-{v.b}</span>t4-{v.a}
