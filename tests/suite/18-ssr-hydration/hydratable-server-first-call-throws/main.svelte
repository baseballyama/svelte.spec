<script>
	import { hydratable } from 'svelte';
	let failed = false;
	try {
		hydratable('k', () => {
			throw new Error('boom');
		});
	} catch {
		failed = true;
	}
	const a = hydratable('k', () => ({ n: 2 }));
	const b = hydratable('k', () => ({ n: 2 }));
</script>

<p>{failed} {a.n} {a === b}</p>
