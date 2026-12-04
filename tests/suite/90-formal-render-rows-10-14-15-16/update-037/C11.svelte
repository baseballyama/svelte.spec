<script>
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
</script>

<i id="m1.0.0.0"></i>
<C12 />
<C13 />
