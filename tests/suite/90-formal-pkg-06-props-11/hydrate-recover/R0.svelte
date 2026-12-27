<svelte:options customElement={{ tag: 'ce-f-p0611-hydrate-recover' }} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import { plan } from './plan.js';
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';

	const fail = plan.shift();
	if (fail === 'script') throw new Error('script');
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
	let n = $state(0);
	function finish() {
		if (fail === 'user') throw new Error('user');
		if (fail === 'svelte') n++;
		return '';
	}
	export function setKey(value) {
		key0 = value;
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
{#if key0 === 0}<B />{:else if key0 === 1}<C {...rest} />{/if}
<A {...rest} b={a} />
{#if finish()}never{/if}
