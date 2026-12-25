<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./u.js'), () => import('./a.svelte'), () => import('./b.svelte'), () => import('./c.svelte'), () => import('./d.svelte'), () => import('./e.svelte'), () => import('./f.svelte'), () => import('./g.svelte'), () => import('./h.svelte')];
</script>
