<script>
	let { q } = $props();
	let s0 = $state(1);
	let s1 = $state(0);
	const items = (n) => (n ? [...String(n)].map(Number) : []);
</script>

{#await await q(0, s0)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}<u>{await q(1, s0)}</u>{#if s1}{#await await q(2, s0)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}{:else}{#await await q(3, s1)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}{/if}
