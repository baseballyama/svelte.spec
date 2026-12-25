<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	script('child');
	onMount(() => ran('onMount', 'child mount'));
	$effect(() => ran('effect', 'child effect'));
</script>

<b {...v.o} {@attach att('b attachment')} use:act={'b action'}></b>
