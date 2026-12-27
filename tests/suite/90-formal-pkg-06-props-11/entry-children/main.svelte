<svelte:options customElement={{ tag: 'ce-f-p0611-entry-children' }} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import A from './A.svelte';
	import C from './C.svelte';
	import D from './D.svelte';
	import L from './L.svelte';

	let { a, ...rest } = $props();
	let key0 = $state(1);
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
<A {...rest} b={a} />
{#if key0 === 0}<C />{:else if key0 === 1}<D {...rest} />{/if}
<L {...rest} />
