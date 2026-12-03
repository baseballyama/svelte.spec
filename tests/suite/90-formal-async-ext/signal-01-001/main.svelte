<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		await f1();
		await tick0();
		return 3;
	}
	async function f1() {
		sig();
		await tick0();
		return 7;
	}
</script>

<svelte:boundary><p>{(await f0(), (sig(), (sig(), (sig(), 4))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{6}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{5}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{6}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
