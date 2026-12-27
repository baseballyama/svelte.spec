<script>
	const initial = (value) => value;
	let o = $state(initial({ p: 5 }));
	let z = $state(initial(0));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { o = { p: 6 }; },
		() => { o = null; },
		() => { z = 1; },
		() => { z = 0; o = { p: 8 }; },
		() => { z = 2; },
	];
	let step = 0;
</script>

<section>{#if true}{@const { p } = log('p', o)}<svelte:boundary>{p}{#snippet failed()}F{/snippet}</svelte:boundary><svelte:boundary><i>{p}</i>{#snippet failed()}G{/snippet}</svelte:boundary>{#if z}<svelte:boundary><b>{p}</b>{#snippet failed()}H{/snippet}</svelte:boundary>{/if}{z}{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
