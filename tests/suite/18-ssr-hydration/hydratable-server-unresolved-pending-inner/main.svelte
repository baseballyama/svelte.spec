<script>
	import { hydratable } from 'svelte';
	const later = (value, ms) => new Promise((r) => setTimeout(() => r(value), ms));
	// the inner promise of a is reachable only through the outer one, which is pending when the content is
	// complete; the outer promise of b has settled then, and its inner one has not
	hydratable('a', () => later({ inner: later('v', 60) }, 40));
	const b = hydratable('b', () => later({ inner: later('v', 60) }, 0));
</script>

<p>{typeof (await b).inner}</p>
<p>{await later('content', 20)}</p>
