<script>
	import Value from './Value.svelte';
	import Self from './Self.svelte';
	let a = $state('value');
	let step = 0;
	const steps = [
		() => { a = undefined; },
		() => { a = 'again'; }
	];
</script><output><Value n="component" children={a}>content</Value><svelte:component this={Value} n="svelte:component" children={a}><b>content</b>{#snippet row()}r{/snippet}</svelte:component><svelte:component this={Value} n="text" children="t">content</svelte:component><Self {a} /></output><button onclick={() => steps[step++]()}>next</button>