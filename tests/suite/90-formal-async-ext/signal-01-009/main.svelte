<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		sig();
		return 8;
	}
	async function f1() {
		sig();
		await f2();
		return 5;
	}
	async function f2() {
		sig();
		return 2;
	}
	async function f3() {
		await tick0();
		return 1;
	}
	async function f4() {
		await tick0();
		return 7;
	}
</script>

<svelte:boundary><p>{8}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), (await tick0(), (await f0(), (await tick0(), 8))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{7}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f1(), (await f3(), (await f4(), 9)))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
