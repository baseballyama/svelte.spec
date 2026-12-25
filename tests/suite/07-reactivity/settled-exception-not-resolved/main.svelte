<script>
	import { settled } from 'svelte';
	let count = $state(0);
	$effect(() => {
		if (count === 1) throw new Error('effect failed');
	});
	function fail() {
		count = 1;
		settled().then(
			() => console.log('resolved'),
			() => console.log('rejected')
		);
	}
	export { fail };
</script>

<p>{count}</p>
