<script>
	import { getContext, onMount } from 'svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	onMount(() => {
		console.log('run 1.1.0.1 0');
		return () => console.log('teardown 1.1.0.1 0 ' + (document.getElementById('m1.1.0.1') !== null));
	});
	console.log('got 1.1.0.1 1 ' + String(getContext('a')));
</script>

<i id="m1.1.0.1"></i>
<C20 />
<C21 />
