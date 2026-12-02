<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

&#123;—&#123;1&lt;1Z x&amp;ba{v0}<i id={v1}>{#if ">\n"}<span data-l="h" onclick={h0}>&#123;é—b—'</span>>bbZ&#123;a{v2}{:else}{v3}Z—'ax"<div><style>b{margin:0}</style></div>{#if v4}{84}{v5}{v6}{/if}{/if}</i>
