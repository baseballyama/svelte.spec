<script>
	let s0 = $state(1);
	let s1 = $state(1);
	// the runs of the effects and blocks: the number and the value
	const runs = [];
	function log(id, value) {
		runs.push([id, value]);
		return value;
	}
	const api = (globalThis.__formal_pkg_08_async_06_order_nested_sync = {
		runs,
		log,
		get s0() { return s0; },
		get s1() { return s1; },
		update(writes) {
			if (0 in writes) s0 = writes[0];
			if (1 in writes) s1 = writes[1];
		}
	});

	$effect.pre(() => void log(0, s0));
	$effect.pre(() => void log(1, s0 + s1));
	$effect(() => void log(6, s1));
</script>

{#if log(2, s0) % 2}{#key log(3, s1)}<i>{log(4, s0)}</i>{/key}{:else}<i>{log(5, s1)}</i>{/if}
