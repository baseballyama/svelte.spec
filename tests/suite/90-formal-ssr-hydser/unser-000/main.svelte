<script>
	import { hydratable } from 'svelte';
	let threw = false;
	try {
		hydratable('v', () => ([null, Promise.resolve(0), new Map([[[], 1e+21], ["😀", new (class K {})()]])]));
	} catch {
		threw = true;
	}
</script>

<p>{threw ? 'threw' : 'returned'}</p>
