<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./a.svelte'), () => import('./b.svelte'), () => import('./u.js'), () => import('./v.js'), () => import('./w.js'), () => import('./x.js'), () => import('./c.svelte')];
</script>
