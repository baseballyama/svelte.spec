<script>
	let s0 = $state(1);
	let s1 = $state(10);
	let s2 = $state(0);
	const d0 = $derived((s0 + s1));

	const logs = [];
	const api = (globalThis.__formal_eager_waits = { logs, handlers: [
		() => {
			s0 = 2;
			logs.push($state.eager((s0 + s1)));
			logs.push(s0);
			s0 = ($state.eager(s0) + 1);
		},
		() => {
			logs.push(s0);
			logs.push($state.eager(d0));
			s2 = 1;
		},
		() => {
			s1 = 20;
		},
		() => {
			s0 = 2;
		},
		() => {
			s1 = 30;
		},
	] });
	logs.push($state.eager((s0 + s1)));
	s1 = ($state.eager(s1) + 1);
	logs.push($state.eager(d0));
	logs.push(s1);

	const pending = [];
	const q = (j, request) => new Promise((resolve) => pending.push({ key: `${j}:${request}`, resolve }));
	api.resolve = (key, value) => {
		for (const p of pending) if (p.key === key) p.resolve(value);
	};
</script>

<p>{await q(0, s0)}</p>
<svelte:boundary>
	<i>{$state.eager(s0)}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{s0}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{($state.eager(d0) + s1)}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{d0}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{($state.eager((s0 + -2)) ? s0 : $state.eager((s0 + s0)))}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
{#if s2}
	<svelte:boundary>
		<i>{$state.eager(s0)}</i>
		{#snippet failed()}<i>failed</i>{/snippet}
	</svelte:boundary>
{:else}
	<i></i>
{/if}
{#if s2}
	<svelte:boundary>
		<i>{s0}</i>
		{#snippet failed()}<i>failed</i>{/snippet}
	</svelte:boundary>
{:else}
	<i></i>
{/if}
