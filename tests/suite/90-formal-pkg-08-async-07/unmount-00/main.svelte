<script>
	import { getAbortSignal, unmount } from 'svelte';
	import Effect from './Effect.svelte';

	let s0 = $state(1);
	let s1 = $state(0);
	let s2 = $state(0);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_unmount_00 = {
		calls,
		unmount,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
				if (i === 2) s2 = v;
			}
		}
	};
</script>

<b>{s1}</b><Effect id={1} v={s1} /><u>{await q(0, s1, true)}</u>{#await await q(1, s1, true)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}{#if s0}<u>{await q(2, s2, true)}</u>{/if}
