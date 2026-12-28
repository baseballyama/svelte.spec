<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { value = 'a.png' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<!-- svelte-ignore hydration_attribute_changed -->
<img alt="" src={value} />
<div>
	<!-- svelte-ignore hydration_attribute_changed -->{@html value}
</div>
