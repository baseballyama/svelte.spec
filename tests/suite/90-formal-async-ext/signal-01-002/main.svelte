<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		sig();
		await f1();
		sig();
		return 8;
	}
	async function f1() {
		sig();
		return 9;
	}
	async function f2() {
		await f3();
		return 3;
	}
	async function f3() {
		return 6;
	}
	async function f4() {
		return 3;
	}
</script>

<svelte:boundary><p>{2}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f0(), (sig(), (await f2(), (await f4(), 1))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), (sig(), 3))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(sig(), (await tick0(), (await tick0(), (await tick0(), 2))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
