<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

> xa'{false}<div><style>.a{color:red}</style></div>
