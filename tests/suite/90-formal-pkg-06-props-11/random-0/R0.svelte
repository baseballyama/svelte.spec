<svelte:options customElement={{ tag: 'ce-f-p0611-random-0-0', shadow: 'none' }} />

<script>
	import { onMount } from 'svelte';
	import { show } from './host.js';
	import F0 from './F0.svelte';
	import F1 from './F1.svelte';
	import F2 from './F2.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(0);
	onMount(() => {
		console.log('R0#0 effect ' + show($host()));
		return () => console.log('R0#0 teardown ' + show($host()));
	});
	$effect.pre(() => console.log('R0#1 script ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<F0 x="1" {...rest} />
{#if key0 === 0}<F1 x="1" {...rest} />{:else if key0 === 1}<F2 x="1" {...rest} />{/if}
