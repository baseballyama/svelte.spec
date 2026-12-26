<script>
	import Child from './Child.svelte';
	const o = { get a() { console.log('get a'); return 1; }, get b() { console.log('get b'); return 2; }, c: 3 };
	let child;
	const steps = [
		() => { child.act(); },
		() => { child.act(); }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...o} bind:this={child} />
