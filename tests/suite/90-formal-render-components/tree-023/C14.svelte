<script>
	import C15 from './C15.svelte';
	$effect.pre(() => {
		console.log('init 0.1.0 0');
	});
	$effect(() => {
		console.log('run 0.1.0 1');
	});
</script>

<i id="m0.1.0"></i>
<C15 />
