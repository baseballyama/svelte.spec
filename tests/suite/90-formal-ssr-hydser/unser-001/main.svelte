<script>
	import { hydratable } from 'svelte';
	let threw = false;
	try {
		hydratable('v', () => ({ "x_y": new RegExp("[0-9]+", "gi"), "b": { "a": { "a": new (class K {})(), "b": new (class K {})() } }, "key": { "a": new Map([]), "key": Promise.resolve(false) } }));
	} catch {
		threw = true;
	}
</script>

<p>{threw ? 'threw' : 'returned'}</p>
