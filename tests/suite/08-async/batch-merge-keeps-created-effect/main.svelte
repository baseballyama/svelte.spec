<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);
	let c = $state(0);
	const releases = {};
	const gates = {};
	for (const name of ['data', 'c1', 'c2']) {
		gates[name] = new Promise((resolve) => (releases[name] = resolve));
	}

	async function load(name, value) {
		if (value > 0) getAbortSignal();
		await gates.data;
		return name + value;
	}

	function create_effect() {
		$effect(() => {
			console.log('created effect');
		});
	}
</script>

<button onclick={() => { b = 1; c = 1; }}>1: b and c</button>
<button onclick={() => (a = 1)}>2: a</button>
<button onclick={() => releases.c1()}>first step of c</button>
<button onclick={() => { a = 2; b = 2; }}>3: a and b</button>
<button onclick={() => releases.c2()}>second step of c</button>
<button onclick={() => releases.data()}>data</button>

<output>
	<svelte:boundary>
		{#snippet pending()}<p>loading a</p>{/snippet}
		<p>{await load('a', a)}</p>
	</svelte:boundary>
	<svelte:boundary>
		{#snippet pending()}<p>loading b</p>{/snippet}
		<p>{await load('b', b)}</p>
		{#if true}
			<p>{c === 0 ? 'c' : (await gates.c1, create_effect(), await gates.c2, 'c')}</p>
		{/if}
	</svelte:boundary>
</output>
