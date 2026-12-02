<script>
	import { writable } from 'svelte/store';
	const count = writable(3);
	$: doubled = $count * 2;
	$: console.log('ran', doubled);
	count.set(5);
</script>

<p>{doubled}</p>
