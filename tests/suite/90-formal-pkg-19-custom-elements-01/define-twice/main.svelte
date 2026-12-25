<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./a.svelte'), () => import('./b.svelte'), () => import('./c.svelte'), () => import('./d.svelte'), () => import('./e.svelte'), () => import('./u.js'), () => import('./f.svelte'), () => import('./g.svelte'), () => import('./v.js'), () => import('./h.svelte')];
</script>
