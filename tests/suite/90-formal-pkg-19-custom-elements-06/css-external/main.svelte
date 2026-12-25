<script>
	import { mount, unmount } from 'svelte';
	import S0 from './S0.svelte';
	import S1 from './S1.svelte';
	import S2 from './S2.svelte';
	import S3 from './S3.svelte';

	const components = [S0, S1, S2, S3];
	export const add = (c, target) => mount(components[c], { target });
	export const remove = (instance) => unmount(instance);
</script>
