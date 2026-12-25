<script>
	import { stats } from './stats.js';

	let n = $state(0);
	const a = $derived((stats.runs++, n + 1));
	const b = $derived((stats.runs++, a + 1));
	const c = $derived((stats.runs++, b + 1));
	const d = $derived((stats.runs++, c + 1));

	// a read that nothing tracks
	const initial = (() => d)();
</script>

<p>{initial} {d}</p>
