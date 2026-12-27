<svelte:options customElement={{ tag: 'ce-f-p0611-creation-throws-0' }} />

<script module>
	const plan = ["template"];
	let attempts = 0;
</script>

<script>
	import { onDestroy, onMount } from 'svelte';
	import { show } from './host.js';
	import A from './A.svelte';

	const fail = plan[attempts++];
	let { ...rest } = $props();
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
		if (fail === 'template') n++;
		return '';
	}
</script>

<p onclick={(e) => (e.currentTarget.host = $host())}>R0 {show($host())}</p>
<A {...rest} />
{finish()}
