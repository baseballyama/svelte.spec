<script>
	import { hydratable } from 'svelte';
	try {
		hydratable('s', () => {
			console.log('fn1');
			return () => 1;
		});
	} catch {
		console.log('threw');
	}
	const v = hydratable('s', () => {
		console.log('fn2');
		return 2;
	});
</script>

<p>{v}</p>
