<svelte:options customElement={{ tag: 'ce-f-p0611-random-0-1', shadow: 'none' }} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import F3 from './F3.svelte';
	import F4 from './F4.svelte';
	import F6 from './F6.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(0);
	onMount(() => {
		console.log('R1#0 effect ' + show($host()));
		return () => console.log('R1#0 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('R1#1 effect ' + show($host()));
	});
	onDestroy(() => console.log('R1#2 teardown ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<F3 x="1" />
{#if key0 === 0}<F4 x="1" {...rest} />{:else if key0 === 1}<F6 x="1" {...rest} p={a} />{/if}
