<script>
	import Args from './Args.svelte';
	import Self from './Self.svelte';
	let a = $state('p');
	let k = $state(1);
	let step = 0;
	const steps = [
		() => { k = 2; },
		() => { a = 'q'; }
	];
</script><output><Args {k}> {#snippet children(i, { t }, z = 'default')}<b>{i}{t}{z}{a}</b>{/snippet} <!-- c --></Args><svelte:component this={Args} {k}>{#snippet children(i, o)}{i}{o.t}{a}{/snippet}
</svelte:component><Self {a} /></output><button onclick={() => steps[step++]()}>next</button>