<script>
	import { hydratable } from 'svelte';
	let threw = false;
	try {
		hydratable('v', () => (new Map([[[], new Map([[[], new Set([-12n, Symbol("y"), 5e-324])], [[], new RegExp("x", "gimsuy")]])], [[], new Date(0)]])));
	} catch {
		threw = true;
	}
</script>

<p>{threw ? 'threw' : 'returned'}</p>
