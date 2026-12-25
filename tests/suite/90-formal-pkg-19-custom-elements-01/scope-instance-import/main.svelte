<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./lib.js'), () => import('./a.svelte'), () => import('./b.svelte')];
</script>
