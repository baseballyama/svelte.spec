<script>
	import { onMount, setContext } from 'svelte';
	import C16 from './C16.svelte';
	import C19 from './C19.svelte';
	setContext('b', 7);
	onMount(() => {
		console.log('run 0.1 1');
	});
</script>

<i id="m0.1"></i>
<C16 />
<C19 />
