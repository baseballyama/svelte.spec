<script>
	const initial = (value) => value;
	let o = $state(initial(null));
	let z = $state(initial(0));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { z = 1; },
		() => { z = 0; },
		() => { z = 2; },
		() => { z = 0; o = { p: 7 }; },
		() => { z = 3; },
		() => { z = 4; },
	];
	let step = 0;
</script>

<section>{#if true}{@const { p } = log('p', o)}<svelte:boundary>{p}{#snippet failed()}F{/snippet}</svelte:boundary><svelte:boundary>{p}{#snippet failed()}G{/snippet}</svelte:boundary>{#if z}<svelte:boundary><b>{p}</b>{#snippet failed()}H{/snippet}</svelte:boundary>{/if}{z}{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
