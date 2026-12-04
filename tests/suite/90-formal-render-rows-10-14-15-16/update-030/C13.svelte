<script>
	import { setContext } from 'svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	$effect(() => {
		console.log('run 0.1.1.1 0');
	});
	setContext('b', 9);
	$effect(() => {
		console.log('run 0.1.1.1 2');
		return () => console.log('teardown 0.1.1.1 2 ' + (document.getElementById('m0.1.1.1') !== null));
	});
</script>

<i id="m0.1.1.1"></i>
<C14 />
<C15 />
