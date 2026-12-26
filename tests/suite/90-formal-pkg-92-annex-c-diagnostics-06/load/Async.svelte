<script module>
	import { fork, hydratable } from 'svelte';

	try {
		fork(() => {
			console.log('in fork async');
		});
		console.log('fork: ok');
	} catch (e) {
		console.log('fork', e);
	}
	try {
		const v = hydratable('async', () => {
			console.log('in async');
			return 1;
		});
		console.log(`async: ${v}`);
	} catch (e) {
		console.log('async', e);
	}
</script>
