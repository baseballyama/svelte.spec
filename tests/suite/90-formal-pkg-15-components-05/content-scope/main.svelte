<script>
	import Shadow from './Shadow.svelte';
	let a = $state('parent');
	let xs = $state(['x', 'y']);
	let step = 0;
	const steps = [
		() => { a = 'changed'; },
		() => { xs = ['y', 'z', 'w']; }
	];
</script><output><Shadow>{a}</Shadow>{#each xs as x, i}<Shadow x="attribute">{a}{x}{i}<Shadow>{x}{a}</Shadow></Shadow>{/each}</output><button onclick={() => steps[step++]()}>next</button>