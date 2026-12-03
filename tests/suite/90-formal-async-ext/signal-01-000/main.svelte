<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		await tick0();
		return 3;
	}
	async function f1() {
		await tick0();
		sig();
		await tick0();
		return 8;
	}
	async function f2() {
		return 9;
	}
</script>

<svelte:boundary><p>{(await f0(), (sig(), 1))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f1(), 7)}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), 7)}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(sig(), (sig(), (await tick0(), (await f2(), 1))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
