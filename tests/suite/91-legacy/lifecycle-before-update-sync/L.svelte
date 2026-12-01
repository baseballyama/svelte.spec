<script>
	import { beforeUpdate, afterUpdate, onMount } from 'svelte';
	let n = 0;
	$: console.log('reactive', n);
	beforeUpdate(() => console.log('before'));
	onMount(() => console.log('mount'));
	afterUpdate(() => console.log('after'));
	console.log('script');
</script>

<p>{n}</p>
