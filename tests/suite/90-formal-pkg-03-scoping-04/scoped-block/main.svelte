<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
	{
		const a = 1;
		console.log($a);
	}
</script>
