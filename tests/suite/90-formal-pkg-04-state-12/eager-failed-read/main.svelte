<script>
	let s0 = $state(5);

	function need(value) {
		if (value < 0) throw value;
		return value;
	}

	const logs = [];
	const api = (globalThis.__formal_eager_failed_read = { logs, handlers: [
		() => {
			s0 = -1;
		},
		() => {
			s0 = 6;
		},
	] });

	const pending = [];
	const q = (j, request) => new Promise((resolve) => pending.push({ key: `${j}:${request}`, resolve }));
	api.resolve = (key, value) => {
		for (const p of pending) if (p.key === key) p.resolve(value);
	};
</script>

<p>{await q(0, s0)}</p>
<svelte:boundary>
	<i>{$state.eager(need(s0))}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
{#if ((s0 + 1) ? 1 : 0)}
	<svelte:boundary>
		<i>{(s0 + $state.eager(need((s0 + 0))))}</i>
		{#snippet failed()}<i>failed</i>{/snippet}
	</svelte:boundary>
{:else}
	<i></i>
{/if}
