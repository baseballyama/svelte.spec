<script>
	import { untrack } from 'svelte';

	let show = $state(false);
	let count = $state(0);
	let other = $state(0);
	let release_1, release_2;
	const p1 = new Promise((resolve) => (release_1 = resolve));
	const p2 = new Promise((resolve) => (release_2 = resolve));

	$effect(() => {
		console.log(`count:${count}`);
	});

	$effect(() => {
		console.log(`other:${other}`);
	});
</script>

<button onclick={() => (show = true)}>show</button>
<button onclick={() => release_1()}>p1</button>
<button onclick={() => other++}>other</button>
<button onclick={() => release_2()}>p2</button>

<output>
	{#if show}
		<p>{(await p1, untrack(() => count++), await p2, 'ready')}</p>
	{/if}
</output>
