<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	const uid = $props.id();
	script('root', uid);
	$effect(() => ran('effect', 'root effect'));
	onMount(() => ran('onMount', 'root mount'));
	$effect(() => ran('effect', 'root effect 2'));
</script>

<section title={v.a} {@attach att('section attachment')} use:act={'section action'}><p use:act={'p action'} {@attach att('p attachment')} use:act={'p action 2'}>{v.a}</p><C1 /></section>{#if v.yes}<C2 />{:else}<C3 />{/if}<h4 use:act={'h4 action'}>end</h4>
