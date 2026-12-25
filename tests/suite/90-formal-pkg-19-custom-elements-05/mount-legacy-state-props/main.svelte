<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	const props = $state({ a: 2 });
	export const start = (target) => mount(Child, { target, props });
	export const stop = (child) => unmount(child);
	export function write(name, value) {
		props[name] = value;
	}
</script>
