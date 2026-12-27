<svelte:options customElement={{ tag: 'ce-f-p0611-random-1-0' }} />

<script>
	import { show } from './host.js';
	import F0 from './F0.svelte';
	import F1 from './F1.svelte';
	import F3 from './F3.svelte';

	let { ...rest } = $props();
	let key0 = $state(0);
	console.log('R0#0 script ' + show($host()));
	console.log('R0#1 script ' + show($host()));
	console.log('R0#2 script ' + show($host()));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<F0 x="1" {...rest} p={rest.a} />
{#if key0 === 0}<F1 x="1" {...rest} />{:else if key0 === 1}<F3 {...rest} x="1" />{/if}
