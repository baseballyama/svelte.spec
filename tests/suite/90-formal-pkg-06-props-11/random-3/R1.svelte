<svelte:options customElement={{ tag: 'ce-f-p0611-random-3-1' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F12 from './F12.svelte';
	import F13 from './F13.svelte';
	import F8 from './F8.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(1);
	console.log('R1#0 script ' + show($host()));
	$effect.pre(() => console.log('R1#1 script ' + show($host())));
	onDestroy(() => console.log('R1#2 teardown ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<F8 x="1" p={a} />
{#if key0 === 0}<F12 {...rest} x="1" />{:else if key0 === 1}<F13 x="1" {...rest} />{/if}
