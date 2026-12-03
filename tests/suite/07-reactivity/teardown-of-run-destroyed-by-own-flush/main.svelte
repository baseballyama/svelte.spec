<script>
	import { flushSync } from 'svelte';
	let s = $state(0);
	$effect.pre(() => {
		console.log('parent ' + s);
		$effect(() => {
			console.log('child run');
			if (s === 0) {
				s = 1;
				flushSync();
			}
			return () => console.log('child teardown');
		});
	});
</script>
