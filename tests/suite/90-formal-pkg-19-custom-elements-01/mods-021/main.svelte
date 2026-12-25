<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./lib.js'), () => import('./c0.js'), () => import('./c1.svelte'), () => import('./c2.js'), () => import('./c3.svelte'), () => import('./c4.js')];
</script>
