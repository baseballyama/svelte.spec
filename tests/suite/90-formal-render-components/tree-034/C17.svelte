<script>
	import C18 from './C18.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0 0');
	});
	console.log('init 1.0.0 1');
</script>

<i id="m1.0.0"></i>
<C18 />
