<script>
	import { hydratable } from 'svelte';
	let threw = false;
	try {
		hydratable('v', () => (new Set([Promise.resolve(new (class K {})()), new Set(["日本", new URL("https://example.com/"), new RegExp("[0-9]+", "gi")]), new Set([new Date(0), Infinity, (() => 1)])])));
	} catch {
		threw = true;
	}
</script>

<p>{threw ? 'threw' : 'returned'}</p>
