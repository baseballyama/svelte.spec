<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
</script>

<svelte:boundary><p>{(await tick0(), (await tick0(), (sig(), (await tick0(), 1))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(sig(), 3)}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), 1)}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{4}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
