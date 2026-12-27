<svelte:options customElement={{ tag: 'ce-f-p0611-random-2-1', shadow: 'none' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F6 from './F6.svelte';
	import F7 from './F7.svelte';
	import F9 from './F9.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(0);
	onDestroy(() => console.log('R1#0 teardown ' + show($host())));
	$effect.pre(() => console.log('R1#1 script ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<F6 x="1" {...rest} p={a} />
{#if key0 === 0}<F7 x="1" {...rest} />{:else if key0 === 1}<F9 {...rest} x="1" />{/if}
