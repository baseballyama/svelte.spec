<script>
	import { mount, unmount } from 'svelte';
	import R0 from './R0.svelte';
	import R1 from './R1.svelte';

	let { api } = $props();

	// svelte-ignore state_referenced_locally
	api.mount = (k, props) => {
		const target = document.createElement('div');
		document.body.append(target);
		return { target, app: mount([R0, R1][k], { target, props }) };
	};
	// svelte-ignore state_referenced_locally
	api.unmount = unmount;
</script>
