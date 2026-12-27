<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial(null));
	const steps = [
		() => { n = 2; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{@const x = n + 1}{@const bad = o.p}{bad}{#snippet failed()}{x}{/snippet}</svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
