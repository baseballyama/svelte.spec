<svelte:options customElement={{ tag: 'ce-f-p0611-no-shadow-0', shadow: 'none' }} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import A from './A.svelte';
	import B from './B.svelte';

	let { ...rest } = $props();
	let key0 = $state(0);
	console.log('R0#0 script ' + show($host()));
	$effect.pre(() => console.log('R0#1 script ' + show($host())));
	$effect(() => {
		console.log('R0#2 effect ' + show($host()));
		return () => console.log('R0#2 teardown ' + show($host()));
	});
	onMount(() => {
		console.log('R0#3 effect ' + show($host()));
		return () => console.log('R0#3 teardown ' + show($host()));
	});
	onDestroy(() => console.log('R0#4 teardown ' + show($host())));
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
{#if key0 === 0}<A {...rest} />{/if}
<B a="x" />
