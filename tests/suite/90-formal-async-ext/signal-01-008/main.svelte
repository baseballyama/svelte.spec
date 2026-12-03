<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		return 7;
	}
	async function f1() {
		await tick0();
		return 9;
	}
	async function f2() {
		await tick0();
		return 4;
	}
</script>

<svelte:boundary><p>{(await tick0(), (await tick0(), (await tick0(), (await f0(), 9))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), (await tick0(), (await f1(), (await tick0(), 7))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f2(), 3)}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{7}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
