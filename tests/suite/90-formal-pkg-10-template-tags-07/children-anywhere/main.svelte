<script>
	import Deep from './Deep.svelte';
	let a = $state('x');
	let xs = $state([1, 2]);
	let on = $state(true);
	let step = 0;
	const steps = [
		() => { a = 'y'; },
		() => { xs = [3]; a = 'z'; },
		() => { on = false; a = 'v'; },
		() => { on = true; a = 'w'; }
	];
</script><output>{#each xs as v}<Deep {on} {xs}><b>{v}{a}</b>{#if on}!{/if}</Deep>{/each}<svelte:component this={Deep} {on} {xs}>{a}</svelte:component></output><button onclick={() => steps[step++]()}>next</button>