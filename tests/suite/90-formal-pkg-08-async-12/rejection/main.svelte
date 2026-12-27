<script>
	import { calls, q } from './calls.js';
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(5);

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);
	const tag = (n) => [null,"em","strong"][n];
	const titled = (n) => ({ title: n });
	globalThis.__formal_pkg_08_async_12_rejection = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<div><svelte:boundary>{await q(0, s0)}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary>{@html await q(1, s0)}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><p title={await q(2, s0)}><b>{1}</b></p>{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><p {...titled(await q(3, s0))}><b>{1}</b></p>{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><p class:on={await q(4, s0)}><b>{1}</b></p>{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><p style:--w={await q(5, s0)}><b>{1}</b></p>{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><svelte:element this={tag(await q(6, s0))}><b>{1}</b></svelte:element>{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary>{#if await q(7, s0)}<b>{1}</b>{:else}<b>{2}</b>{/if}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary>{#if 0}<b>{1}</b>{:else if await q(8, s0)}<b>{2}</b>{:else}<b>{3}</b>{/if}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary>{#each items(await q(9, s0)) as x0}<b>{x0}</b>{:else}<b>{1}</b>{/each}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary>{#key await q(10, s0)}<b>{1}</b>{/key}{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><div><svelte:boundary><Child p0={await q(11, s0)} />{#snippet failed(error)}<u>{error.message}</u>{/snippet}</svelte:boundary></div><b>{s1}</b>
