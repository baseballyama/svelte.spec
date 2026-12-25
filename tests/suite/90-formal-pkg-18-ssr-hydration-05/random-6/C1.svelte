<script>
	import { onMount } from 'svelte';
	import { script, ran, act } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	const uid = $props.id();
	script('c3', uid);
	onMount(() => ran('onMount', 'e4'));
	$effect(() => ran('effect', 'e5'));
</script>

<div>{@html v.k}</div><C2 /><span lang={v.z} data-n={v.n} role="x" use:act={'u13'}>{v.a}</span><div>{@html v.k}</div>
