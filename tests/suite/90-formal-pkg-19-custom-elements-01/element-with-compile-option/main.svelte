<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./a.svelte'), () => import('./b.svelte'), () => import('./c.svelte'), () => import('./d.svelte'), () => import('./u.js'), () => import('./v.svelte')];
</script>
