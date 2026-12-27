<script>
	import { hydrate, mount, unmount } from 'svelte';
	import R0 from './R0.svelte';
	import { plan } from './plan.js';

	export const api = { hydrate, mount, unmount, R0, plan };
</script>

<R0 />
