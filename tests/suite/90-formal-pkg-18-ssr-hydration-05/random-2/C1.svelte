<script>
	import { onMount } from 'svelte';
	import { script, ran } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	const uid = $props.id();
	script('c3', uid);
	onMount(() => ran('onMount', 'e4'));
</script>

<C2 /><button disabled={v.g} title={v.z}>t19-{v.a}</button>
