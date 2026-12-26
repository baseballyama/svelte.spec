<script>
	import Slots from './Slots.svelte';
	import Self from './Self.svelte';
	let a = $state(1);
	let step = 0;
	const steps = [
		() => { a = 2; }
	];
</script><output>{#each ['u'] as x}<Slots>{#snippet row(i, s)}<b>{i}{s}{a}{x}</b>{/snippet}{#snippet head()}h{x}{/snippet}</Slots><svelte:component this={ Slots }>{#snippet row(i, s)}<b>{i}{s}{a}{x}</b>{/snippet}{#snippet head()}{@render row(0, 'h')}{/snippet}</svelte:component>{/each}<svelte:component this={Slots}><p>{#snippet row(i, s)}nested {i}{s}{/snippet}{@render row(5, 'n')}</p></svelte:component><Self a={a} /></output><button onclick={() => steps[step++]()}>next</button>