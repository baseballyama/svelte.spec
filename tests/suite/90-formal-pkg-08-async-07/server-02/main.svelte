<script>
	let { q } = $props();
	let s0 = $state(1);
	let s1 = $state(0);
	const items = (n) => (n ? [...String(n)].map(Number) : []);
</script>

<b>{s1}</b>{#await await q(0, s0) then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}<u>{await q(1, s0)}</u>{#await await q(2, s0) then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}
