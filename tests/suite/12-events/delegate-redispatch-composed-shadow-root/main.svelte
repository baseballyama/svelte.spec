<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	export function add(target) {
		const app = mount(Inner, { target });
		return () => unmount(app);
	}
</script>

<div onclick={() => console.log('host')}></div>
