<script>
	import { S, D, name, steps } from './shared.svelte.js';
	import Inner from './Inner.svelte';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		console.log('eval', d0_id);
		let a = 0;
		a += num(S[0]());
		if (a >= 1) throw 'x' + a;
		return a;
	});
	D.push(() => d0);
</script>

{#each steps as step}<button onclick={() => typeof step === "function" && step()}></button>{/each}
<svelte:boundary>
	<Inner />
	{#snippet failed(e)}<p>boundary 0: {name(e)}</p>{/snippet}
</svelte:boundary>
