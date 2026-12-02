<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	export function mountChild(target) {
		const app = mount(Child, { target });
		return () => unmount(app);
	}
</script>
