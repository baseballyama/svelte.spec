<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	export function mountInner(target) {
		const app = mount(Inner, { target });
		return () => unmount(app);
	}
</script>

<button onclick={(e) => { console.log('a'); e.stopPropagation(); }}>a</button>
