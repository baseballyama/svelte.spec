<script>
	import Frame from './Frame.svelte';
	import Self from './Self.svelte';
	let a = $state('x');
	let xs = $state([1]);
	let step = 0;
	const steps = [
		() => { a = 'y'; },
		() => { xs = [2, 3]; },
		() => { a = 'z'; xs = []; }
	];
</script><output><Frame> <b>{a}</b> <i>1</i> {a} </Frame><svelte:component this={Frame}>{#each xs as v}<b>{v}{a}</b>{:else}none {a}{/each}{#snippet row()}r{a}{/snippet}</svelte:component><Self {a} /><Frame><svelte:component this={Frame}>{a}</svelte:component></Frame></output><button onclick={() => steps[step++]()}>next</button>