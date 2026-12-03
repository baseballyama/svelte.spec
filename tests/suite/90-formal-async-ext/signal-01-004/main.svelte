<script>
	import { getAbortSignal } from 'svelte';

	const tick0 = () => Promise.resolve(0);
	const sig = () => getAbortSignal();
	async function f0() {
		await f1();
		sig();
		await f3();
		return 3;
	}
	async function f1() {
		sig();
		await f2();
		return 3;
	}
	async function f2() {
		return 8;
	}
	async function f3() {
		return 7;
	}
	async function f4() {
		return 5;
	}
	async function f5() {
		await f6();
		return 4;
	}
	async function f6() {
		await f7();
		await tick0();
		return 6;
	}
	async function f7() {
		sig();
		return 4;
	}
	async function f8() {
		sig();
		return 4;
	}
</script>

<svelte:boundary><p>{(sig(), (sig(), 5))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f0(), (sig(), (await tick0(), 5)))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await tick0(), (await tick0(), (sig(), (await f4(), 9))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
<svelte:boundary><p>{(await f5(), (sig(), (await f8(), (await tick0(), 6))))}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>
