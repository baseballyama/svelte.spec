<script>
	import { onMount, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('init r 1');
	$effect.pre(() => {
		console.log('init r 2');
	});
	setContext('a', 9);
</script>

<i id="mr"></i>
<C1 />
<C2 />
