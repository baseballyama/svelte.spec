<svelte:options customElement={{ tag: 'ce-f-p0611-random-2-0', shadow: 'none' }} />

<script>
	import { show } from './host.js';
	import F0 from './F0.svelte';
	import F4 from './F4.svelte';
	import F5 from './F5.svelte';

	let { ...rest } = $props();
	let key0 = $state(0);
	$effect.pre(() => console.log('R0#0 script ' + show($host())));
	$effect.pre(() => console.log('R0#1 script ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<F0 x="1" {...rest} />
{#if key0 === 0}<F4 p={rest.a} {...rest} x="1" />{:else if key0 === 1}<F5 x="1" {...rest} p={rest.a} />{/if}
