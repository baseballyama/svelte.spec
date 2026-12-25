<script>
	// the modules are evaluated one after the other by the test
	export const load = [() => import('./m1.svelte'), () => import('./m2.svelte'), () => import('./m3.svelte'), () => import('./m4.svelte'), () => import('./m5.svelte'), () => import('./m6.svelte')];
</script>
