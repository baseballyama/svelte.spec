<script>
	import Slots from './Slots.svelte';
	import Self from './Self.svelte';
	let a = $state('value');
	let row = $state('short');
	let step = 0;
	const steps = [
		() => { a = undefined; row = null; },
		() => { a = 'again'; }
	];
</script><output><svelte:component this={Slots} row={a}>{#snippet row(i)}block {i}{a}{/snippet}</svelte:component><svelte:component row="text" this={Slots}>{#snippet row()}block{/snippet}content</svelte:component><svelte:component this={Slots} {row} head>{#snippet row()}block{/snippet}{#snippet head()}head{/snippet}</svelte:component><svelte:component this={Slots} children={a}> {#snippet children()}block{/snippet}</svelte:component><Self {a} /></output><button onclick={() => steps[step++]()}>next</button>