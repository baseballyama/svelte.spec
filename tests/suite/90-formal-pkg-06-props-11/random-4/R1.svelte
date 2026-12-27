<svelte:options customElement={{ tag: 'ce-f-p0611-random-4-1', shadow: 'none' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F11 from './F11.svelte';
	import F13 from './F13.svelte';
	import F6 from './F6.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(0);
	$effect.pre(() => console.log('R1#0 script ' + show($host())));
	onDestroy(() => console.log('R1#1 teardown ' + show($host())));
	$effect(() => {
		console.log('R1#2 effect ' + show($host()));
	});
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<F6 x="1" />
{#if key0 === 0}<F11 x="1" {...rest} />{:else if key0 === 1}<F13 x="1" {...rest} />{/if}
