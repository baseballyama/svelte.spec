<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./lib.js'), () => import('./c0.svelte'), () => import('./c1.svelte'), () => import('./c2.svelte'), () => import('./c3.js'), () => import('./c4.js'), () => import('./c5.svelte'), () => import('./c6.js'), () => import('./c7.svelte'), () => import('./c8.svelte')];
</script>
