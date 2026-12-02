<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<div><style>.a{color:red}</style></div><mark>{v0}<div id={6}>{#key "11 Z1"}x"Z{v1}{/key}</div><label><span data-l="h" onclick={h0}>{v2}{v3}</span></label></mark>
