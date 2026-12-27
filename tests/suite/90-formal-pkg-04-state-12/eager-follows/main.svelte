<script>
	let s0 = $state(1);
	let s1 = $state(10);
	const d0 = $derived((s0 + s1));

	function need(value) {
		if (value < 0) throw value;
		return value;
	}

	const logs = [];
	const api = (globalThis.__formal_eager_follows = { logs, handlers: [
		() => {
			s0 = 2;
			logs.push($state.eager(d0));
			logs.push(d0);
		},
		() => {
			s1 = 20;
			s1 = ($state.eager(s1) + 1);
			logs.push($state.eager(s1));
		},
		() => {
			s0 = 1;
		},
		() => {
			s1 = 5;
			logs.push($state.eager(need(-3)));
			s1 = 6;
		},
		() => {
			s1 = -7;
		},
	] });
	logs.push($state.eager(d0));
	s0 = ($state.eager(s1) + -7);
	logs.push($state.eager((s0 + d0)));
	logs.push($state.eager(s0));
</script>

<svelte:boundary>
	<i>{$state.eager(s0)}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{($state.eager(d0) + $state.eager(s1))}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<i>{($state.eager((s0 + -2)) ? $state.eager(s1) : s0)}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
{#if (s0 + -1)}
	<svelte:boundary>
		<i>{$state.eager((s0 + s1))}</i>
		{#snippet failed()}<i>failed</i>{/snippet}
	</svelte:boundary>
{:else}
	<i></i>
{/if}
<svelte:boundary>
	<i>{$state.eager(need((s1 + s0)))}</i>
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
