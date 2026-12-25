<script>
	import { onMount } from 'svelte';
	import { script, ran, act } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c9', uid);
	onMount(() => ran('onMount', 'e10'));
</script>

<p>{v.n}</p><button disabled={v.g} title={v.z} use:act={'u12'}>t11-{v.n}</button>
