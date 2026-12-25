<script>
	import { mount, unmount } from 'svelte';
	import S0 from './S0.svelte';
	import S1 from './S1.svelte';

	const components = [S0, S1];
	export const add = (c, target) => mount(components[c], { target });
	export const remove = (instance) => unmount(instance);
</script>
