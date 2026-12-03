<script>
	import { hydratable } from 'svelte';
	let threw = false;
	try {
		hydratable('v', () => ({ "x_y": Promise.resolve({  }), "b": new Set([new Date(1700000000000), { "a": -0, "$d": "\u2028\u2029", "key": (() => 1) }]) }));
	} catch {
		threw = true;
	}
</script>

<p>{threw ? 'threw' : 'returned'}</p>
