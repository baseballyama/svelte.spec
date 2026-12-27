<svelte:options customElement={{ tag: 'ce-f-p0611-random-1-1', shadow: 'none' }} />

<script>
	import { onDestroy } from 'svelte';
	import { show } from './host.js';
	import F10 from './F10.svelte';
	import F4 from './F4.svelte';
	import F7 from './F7.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(1);
	onDestroy(() => console.log('R1#0 teardown ' + show($host())));
	onDestroy(() => console.log('R1#1 teardown ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R1 {show($host())}</p>
<F4 x="1" {...rest} p={a} />
{#if key0 === 0}<F7 {...rest} x="1" />{:else if key0 === 1}<F10 x="1" />{/if}
