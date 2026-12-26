<script>
	let { q } = $props();
	let s0 = $state(0);
	let s1 = $state(1);
	let s2 = $state(23);
	const items = (n) => (n ? [...String(n)].map(Number) : []);
</script>

{#if s0}<u>{await q(0, s1)}</u>{:else}<u>{await q(1, s1)}</u>{/if}{#if s1}<u>{await q(2, s1)}</u>{#if s0}<u>{await q(3, s0)}</u>{/if}{:else}<u>{await q(4, s1)}</u>{/if}{#each items(s2) as it0 (it0)}<u>{await q(5, it0)}</u>{:else}<u>{await q(6, s0)}</u>{/each}{#each items(s0) as it0 (it0)}<u>{await q(7, it0)}</u>{:else}<u>{await q(8, s2)}</u>{/each}
